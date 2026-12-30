import Sabrina.Semantics.OWL2.SpecDL
import Sabrina.Semantics.Data.Datatypes

/-! Sanity checks and negative tests for the independent W3C OWL 2 DL
specification `Sabrina.OWL2.SpecDL`:
1. Basic properties: `OWL2DLRegular → OWL2DL`, exact 33-datatype match with
   `datatypeMap.builtin`, and membership-invariance (duplicating or reordering
   axioms preserves both `OWL2DL` and `OWL2DLRegular`).
2. Positive witness: a local copy of `concreteStrictOntology` (datatype
   definition + property chain + cardinality restriction) satisfies
   `OWL2DLRegular datatypeMap`.
3. Negative witnesses: for every restriction in `SpecDL`, a minimal ontology
   violating only that restriction, with a proof of `¬ OWL2DL datatypeMap`,
   including the invalid examples printed in W3C OWL 2 Syntax §11.2. -/

namespace Sabrina.OWL2.SpecDL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes (datatypeMap supportedDatatype xsd rdf)

/-! ### 1. Basic Properties and Membership Invariance -/

theorem OWL2DLRegular.toOWL2DL {d : DatatypeMap} {o : Ontology}
    (h : OWL2DLRegular d o) : OWL2DL d o := by
  obtain ⟨h1, h2, h3, h4, ⟨lt, hirr, htr, hinv, hnp, _, _, hch⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨lt, hirr, htr, hinv, hnp, hch⟩, h6⟩

theorem owl2DatatypeMapIRIs_length : owl2DatatypeMapIRIs.length = 33 := by
  decide

private def integerDatatypeList : List (IRI × Datatypes.IntegerBounds) :=
  [(xsd "integer", {}),
   (xsd "nonNegativeInteger", { lower := some 0 }),
   (xsd "nonPositiveInteger", { upper := some 0 }),
   (xsd "positiveInteger", { lower := some 1 }),
   (xsd "negativeInteger", { upper := some (-1) }),
   (xsd "long", ⟨some (-(2 ^ 63)), some (2 ^ 63 - 1)⟩),
   (xsd "int", ⟨some (-(2 ^ 31)), some (2 ^ 31 - 1)⟩),
   (xsd "short", ⟨some (-(2 ^ 15)), some (2 ^ 15 - 1)⟩),
   (xsd "byte", ⟨some (-(2 ^ 7)), some (2 ^ 7 - 1)⟩),
   (xsd "unsignedLong", ⟨some 0, some (2 ^ 64 - 1)⟩),
   (xsd "unsignedInt", ⟨some 0, some (2 ^ 32 - 1)⟩),
   (xsd "unsignedShort", ⟨some 0, some (2 ^ 16 - 1)⟩),
   (xsd "unsignedByte", ⟨some 0, some (2 ^ 8 - 1)⟩)]

private theorem integerBounds_eq (t : IRI) :
    Datatypes.integerBounds t = integerDatatypeList.lookup t := rfl

private theorem inOWL2DatatypeMap_of_supported {dt : IRI}
    (h : supportedDatatype dt = true) : InOWL2DatatypeMap dt := by
  unfold supportedDatatype Datatypes.findDatatype at h
  rw [integerBounds_eq] at h
  unfold InOWL2DatatypeMap owl2DatatypeMapIRIs
  simp only [rdfPrefix, xsdPrefix, owlPrefix, List.mem_cons, List.not_mem_nil, or_false]
  by_cases h1 : dt = xsd "boolean"
  · subst h1; simp [xsd]
  rw [ite_eq_right h1] at h
  by_cases h2 : dt = xsd "decimal"
  · subst h2; simp [xsd]
  rw [ite_eq_right h2] at h
  by_cases h3 : dt = Datatypes.owlRational
  · subst h3; simp [Datatypes.owlRational]
  rw [ite_eq_right h3] at h
  by_cases h4 : dt = Datatypes.owlReal
  · subst h4; simp [Datatypes.owlReal]
  rw [ite_eq_right h4] at h
  by_cases h5 : dt = xsd "float"
  · subst h5; simp [xsd]
  rw [ite_eq_right h5] at h
  by_cases h6 : dt = xsd "double"
  · subst h6; simp [xsd]
  rw [ite_eq_right h6] at h
  by_cases h7 : dt = rdf "PlainLiteral"
  · subst h7; simp [rdf]
  rw [ite_eq_right h7] at h
  by_cases h8 : dt = xsd "string"
  · subst h8; simp [xsd]
  rw [ite_eq_right h8] at h
  by_cases h9 : dt = xsd "normalizedString"
  · subst h9; simp [xsd]
  rw [ite_eq_right h9] at h
  by_cases h10 : dt = xsd "token"
  · subst h10; simp [xsd]
  rw [ite_eq_right h10] at h
  by_cases h11 : dt = xsd "language"
  · subst h11; simp [xsd]
  rw [ite_eq_right h11] at h
  by_cases h12 : dt = xsd "NMTOKEN"
  · subst h12; simp [xsd]
  rw [ite_eq_right h12] at h
  by_cases h13 : dt = xsd "Name"
  · subst h13; simp [xsd]
  rw [ite_eq_right h13] at h
  by_cases h14 : dt = xsd "NCName"
  · subst h14; simp [xsd]
  rw [ite_eq_right h14] at h
  by_cases h15 : dt = xsd "anyURI"
  · subst h15; simp [xsd]
  rw [ite_eq_right h15] at h
  by_cases h16 : dt = xsd "hexBinary"
  · subst h16; simp [xsd]
  rw [ite_eq_right h16] at h
  by_cases h17 : dt = xsd "base64Binary"
  · subst h17; simp [xsd]
  rw [ite_eq_right h17] at h
  by_cases h18 : dt = xsd "dateTime"
  · subst h18; simp [xsd]
  rw [ite_eq_right h18] at h
  by_cases h19 : dt = xsd "dateTimeStamp"
  · subst h19; simp [xsd]
  rw [ite_eq_right h19] at h
  by_cases h20 : dt = rdf "XMLLiteral"
  · subst h20; simp [rdf]
  rw [ite_eq_right h20] at h
  simp only [Option.isSome_map, integerDatatypeList, List.lookup] at h
  split at h <;> try (rename_i e; rw [beq_iff_eq.mp e]; simp [xsd])
  split at h <;> try (rename_i e; rw [beq_iff_eq.mp e]; simp [xsd])
  split at h <;> try (rename_i e; rw [beq_iff_eq.mp e]; simp [xsd])
  split at h <;> try (rename_i e; rw [beq_iff_eq.mp e]; simp [xsd])
  split at h <;> try (rename_i e; rw [beq_iff_eq.mp e]; simp [xsd])
  split at h <;> try (rename_i e; rw [beq_iff_eq.mp e]; simp [xsd])
  split at h <;> try (rename_i e; rw [beq_iff_eq.mp e]; simp [xsd])
  split at h <;> try (rename_i e; rw [beq_iff_eq.mp e]; simp [xsd])
  split at h <;> try (rename_i e; rw [beq_iff_eq.mp e]; simp [xsd])
  split at h <;> try (rename_i e; rw [beq_iff_eq.mp e]; simp [xsd])
  split at h <;> try (rename_i e; rw [beq_iff_eq.mp e]; simp [xsd])
  split at h <;> try (rename_i e; rw [beq_iff_eq.mp e]; simp [xsd])
  split at h <;> try (rename_i e; rw [beq_iff_eq.mp e]; simp [xsd])
  simp at h

private theorem supported_of_inOWL2DatatypeMap {dt : IRI}
    (h : InOWL2DatatypeMap dt) : supportedDatatype dt = true := by
  have hall : owl2DatatypeMapIRIs.all supportedDatatype = true := by decide
  exact List.all_eq_true.mp hall dt h

theorem inOWL2DatatypeMap_iff_builtin (dt : IRI) :
    InOWL2DatatypeMap dt ↔ datatypeMap.builtin dt :=
  ⟨supported_of_inOWL2DatatypeMap, inOWL2DatatypeMap_of_supported⟩

private theorem roleStep_congr {o1 o2 : Ontology} (h : ∀ ax, ax ∈ o1 ↔ ax ∈ o2)
    {r s : ObjectProperty} (hs : RoleStep o1 r s) : RoleStep o2 r s := by
  induction hs with
  | sub hm => exact .sub ((h _).mp hm)
  | equiv hm hr hs => exact .equiv ((h _).mp hm) hr hs
  | invLR hm => exact .invLR ((h _).mp hm)
  | invRL hm => exact .invRL ((h _).mp hm)
  | symm hm => exact .symm ((h _).mp hm)
  | conv _ ih => exact .conv ih

private theorem rolePath_congr {o1 o2 : Ontology} (h : ∀ ax, ax ∈ o1 ↔ ax ∈ o2)
    {r s : ObjectProperty} (hp : RolePath o1 r s) : RolePath o2 r s := by
  induction hp with
  | refl r => exact .refl r
  | step hs => exact .step (roleStep_congr h hs)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem composite_congr {o1 o2 : Ontology} (h : ∀ ax, ax ∈ o1 ↔ ax ∈ o2)
    {r : ObjectProperty} : Composite o1 r ↔ Composite o2 r := by
  simp only [Composite, h]

private theorem simpleRole_congr {o1 o2 : Ontology} (h : ∀ ax, ax ∈ o1 ↔ ax ∈ o2)
    {r : ObjectProperty} : SimpleRole o1 r ↔ SimpleRole o2 r := by
  have hsym : ∀ ax, ax ∈ o2 ↔ ax ∈ o1 := fun ax => (h ax).symm
  exact ⟨fun hs r' hp => mt (composite_congr h).mpr (hs r' (rolePath_congr hsym hp)),
         fun hs r' hp => mt (composite_congr h).mp (hs r' (rolePath_congr h hp))⟩

private theorem simpleRolesInClassExpr_congr {o1 o2 : Ontology} (h : ∀ ax, ax ∈ o1 ↔ ax ∈ o2)
    (c : ClassExpr) : SimpleRolesInClassExpr o1 c ↔ SimpleRolesInClassExpr o2 c := by
  induction c with
  | named _ | oneOf _ | objectValue _ _ | dataSome _ _ | dataAll _ _
  | dataValue _ _ | dataMin _ _ _ | dataMax _ _ _ | dataExact _ _ _ => exact Iff.rfl
  | complement _ ih | objectSome _ _ ih | objectAll _ _ ih => exact ih
  | intersection _ _ iha ihb | union _ _ iha ihb => exact and_congr iha ihb
  | objectSelf _ => exact simpleRole_congr h
  | objectMin _ _ _ ih | objectMax _ _ _ ih | objectExact _ _ _ ih =>
      exact and_congr (simpleRole_congr h) ih

private theorem simpleRolesInAxiom_congr {o1 o2 : Ontology} (h : ∀ ax, ax ∈ o1 ↔ ax ∈ o2)
    (ax : Axiom) : SimpleRolesInAxiom o1 ax ↔ SimpleRolesInAxiom o2 ax := by
  cases ax with
  | subClassOf a b =>
      exact and_congr (simpleRolesInClassExpr_congr h a) (simpleRolesInClassExpr_congr h b)
  | equivalentClasses cs | disjointClasses cs | disjointUnion _ cs =>
      exact forall_congr' fun c => imp_congr Iff.rfl (simpleRolesInClassExpr_congr h c)
  | objectPropertyDomain _ c | objectPropertyRange _ c | dataPropertyDomain _ c
  | hasKey c _ _ | classAssertion c _ =>
      exact simpleRolesInClassExpr_congr h c
  | functionalObjectProperty _ | inverseFunctionalObjectProperty _
  | irreflexiveObjectProperty _ | asymmetricObjectProperty _ =>
      exact simpleRole_congr h
  | disjointObjectProperties rs =>
      exact forall_congr' fun r => imp_congr Iff.rfl (simpleRole_congr h)
  | _ => exact Iff.rfl

private theorem anonEdge_congr {o1 o2 : Ontology} (h : ∀ ax, ax ∈ o1 ↔ ax ∈ o2)
    {x y : AnonId} : AnonEdge o1 x y ↔ AnonEdge o2 x y := by
  simp only [AnonEdge, h]

private theorem anonWalk_congr {o1 o2 : Ontology} (h : ∀ ax, ax ∈ o1 ↔ ax ∈ o2)
    {s p c : AnonId} (hw : AnonWalk o1 s p c) : AnonWalk o2 s p c := by
  induction hw with
  | single he => exact .single ((anonEdge_congr h).mp he)
  | step _ he hne ih => exact .step ih ((anonEdge_congr h).mp he) hne

private theorem anonConnected_congr {o1 o2 : Ontology} (h : ∀ ax, ax ∈ o1 ↔ ax ∈ o2)
    {x y : AnonId} (hc : AnonConnected o1 x y) : AnonConnected o2 x y := by
  induction hc with
  | refl => exact .refl _
  | step _ he ih => exact .step ih ((anonEdge_congr h).mp he)

/-- Membership invariance of `OWL2DL`: duplicating or reordering axioms in `o`
preserves `OWL2DL d o`. -/
theorem OWL2DL_of_mem_iff {d : DatatypeMap} {o1 o2 : Ontology}
    (h : ∀ ax, ax ∈ o1 ↔ ax ∈ o2) : OWL2DL d o1 ↔ OWL2DL d o2 := by
  have hsym : ∀ ax, ax ∈ o2 ↔ ax ∈ o1 := fun ax => (h ax).symm
  have go : ∀ {a b : Ontology}, (∀ ax, ax ∈ a ↔ ax ∈ b) → OWL2DL d a → OWL2DL d b := by
    intro a b hab ⟨h1, h2, ⟨hdt1, hdt2⟩, h4, ⟨lt, hirr, htr, hinv, hnp, hch⟩,
      ⟨ha1, ha2, ha3, ha4⟩⟩
    have hba : ∀ ax, ax ∈ b ↔ ax ∈ a := fun ax => (hab ax).symm
    refine ⟨fun ax hax => h1 ax ((hab ax).mpr hax),
      fun ax hax => h2 ax ((hab ax).mpr hax),
      ⟨?_, ?_⟩,
      fun ax hax => (simpleRolesInAxiom_congr hab ax).mp (h4 ax ((hab ax).mpr hax)),
      ⟨lt, hirr, htr, hinv, fun r s hlt hp => hnp r s hlt (rolePath_congr hba hp),
        fun rs s hmem hlen => hch rs s ((hab _).mpr hmem) hlen⟩,
      ⟨fun ax hax => ha1 ax ((hab ax).mpr hax),
       fun x prev hw => ha2 x prev (anonWalk_congr hba hw),
       fun x y ax1 ax2 h1' h2' => ha3 x y ax1 ax2 ((hab _).mpr h1') ((hab _).mpr h2'),
       ?_⟩⟩
    · intro dt ⟨ax, hax, hocc⟩
      have hd := hdt1 dt ⟨ax, (hab ax).mpr hax, hocc⟩
      simp only [DefinedIn, DefinedBySingle, hab] at hd ⊢
      exact hd
    · obtain ⟨ltD, hirrD, htrD, hdefD⟩ := hdt2
      exact ⟨ltD, hirrD, htrD, fun dt dr hmem => hdefD dt dr ((hab _).mpr hmem)⟩
    · intro x ⟨ax, hax, hocc⟩
      obtain ⟨y, hconn, hlink⟩ := ha4 x ⟨ax, (hab ax).mpr hax, hocc⟩
      refine ⟨y, anonConnected_congr hab hconn, fun ax1 ax2 h1' h2' =>
        hlink ax1 ax2 ((hab _).mpr h1') ((hab _).mpr h2')⟩
  exact ⟨go h, go hsym⟩

/-- Membership invariance of `OWL2DLRegular`: duplicating or reordering axioms
in `o` preserves `OWL2DLRegular d o`. -/
theorem OWL2DLRegular_of_mem_iff {d : DatatypeMap} {o1 o2 : Ontology}
    (h : ∀ ax, ax ∈ o1 ↔ ax ∈ o2) : OWL2DLRegular d o1 ↔ OWL2DLRegular d o2 := by
  have hsym : ∀ ax, ax ∈ o2 ↔ ax ∈ o1 := fun ax => (h ax).symm
  have go : ∀ {a b : Ontology}, (∀ ax, ax ∈ a ↔ ax ∈ b) →
      OWL2DLRegular d a → OWL2DLRegular d b := by
    intro a b hab hreg
    have hba : ∀ ax, ax ∈ b ↔ ax ∈ a := fun ax => (hab ax).symm
    obtain ⟨h1, h2, h3, h4, _, h6⟩ := (OWL2DL_of_mem_iff hab).mp hreg.toOWL2DL
    obtain ⟨_, _, _, _, ⟨lt, hirr, htr, hinv, hnp, hL, hR, hch⟩, _⟩ := hreg
    exact ⟨h1, h2, h3, h4,
      ⟨lt, hirr, htr, hinv,
       fun r s hlt hp => hnp r s hlt (rolePath_congr hba hp),
       fun r s t hp hlt => hL r s t (rolePath_congr hba hp) hlt,
       fun r s t hlt hp => hR r s t hlt (rolePath_congr hba hp),
       fun rs s hmem hlen => hch rs s ((hab _).mpr hmem) hlen⟩,
      h6⟩
  exact ⟨go h, go hsym⟩

/-! ### 2. Reusable Helpers for Concrete Ontologies -/

private theorem not_hasPrefix_of_head_ne {p s : IRI} {cp cs : Char}
    (hp : p.toList.head? = some cp) (hs : s.toList.head? = some cs) (hne : cp ≠ cs) :
    ¬ HasPrefix p s := by
  rintro ⟨t, ht⟩
  cases hpl : p.toList with
  | nil => rw [hpl] at hp; cases hp
  | cons a as =>
    rw [hpl] at hp ht
    injection hp with ha; subst ha
    rw [← ht] at hs
    injection hs with heq
    exact hne heq

private theorem not_inReserved_of_head_u {s : IRI} (hs : s.toList.head? = some 'u') :
    ¬ InReservedVocabulary s := by
  have hne : ('h' : Char) ≠ 'u' := by decide
  rintro (h | h | h | h)
  · exact not_hasPrefix_of_head_ne (p := rdfPrefix) (by decide) hs hne h
  · exact not_hasPrefix_of_head_ne (p := rdfsPrefix) (by decide) hs hne h
  · exact not_hasPrefix_of_head_ne (p := xsdPrefix) (by decide) hs hne h
  · exact not_hasPrefix_of_head_ne (p := owlPrefix) (by decide) hs hne h

private theorem hasPrefix_append (p rest : IRI) : HasPrefix p (p ++ rest) := by
  refine ⟨rest.toList, ?_⟩
  simp [String.toList_append]

private theorem xsdInteger_inMap : InOWL2DatatypeMap (xsd "integer") :=
  (inOWL2DatatypeMap_iff_builtin _).mpr (show supportedDatatype (xsd "integer") = true by decide)

/-! ### 3. Positive Witness: Local Copy of `concreteStrictOntology` -/

/-- Local copy of `concreteStrictOntology` (from `FastRuntimeComplete.lean`):
exercises a `DatatypeDefinition`, a `SubObjectPropertyOf` property chain, and
an `ObjectMinCardinality` restriction. -/
def concreteStrictOntology : Ontology :=
  [ .datatypeDefinition "urn:example:PosInt"
      (.restriction (xsd "integer") [⟨xsd "minInclusive", ⟨"1", xsd "integer"⟩⟩]),
    .dataPropertyRange "urn:example:age" (.datatype "urn:example:PosInt"),
    .subObjectPropertyChain [.named "urn:example:hasParent", .named "urn:example:hasBrother"]
      (.named "urn:example:hasUncle"),
    .subClassOf (.named "urn:example:Parent")
      (.objectMin 1 (.named "urn:example:hasChild") (.named "urn:example:Person")) ]

private theorem concreteStrict_roleStep_false {r s : ObjectProperty}
    (hs : RoleStep concreteStrictOntology r s) : False := by
  induction hs with
  | sub hm => simp [concreteStrictOntology] at hm
  | equiv hm _ _ => simp [concreteStrictOntology] at hm
  | invLR hm => simp [concreteStrictOntology] at hm
  | invRL hm => simp [concreteStrictOntology] at hm
  | symm hm => simp [concreteStrictOntology] at hm
  | conv _ ih => exact ih

private theorem concreteStrict_rolePath_eq {r s : ObjectProperty}
    (hp : RolePath concreteStrictOntology r s) : r = s := by
  induction hp with
  | refl _ => rfl
  | step hs => exact (concreteStrict_roleStep_false hs).elim
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- `concreteStrictOntology` satisfies `OWL2DLRegular datatypeMap`. -/
theorem concreteStrictOntology_OWL2DLRegular :
    OWL2DLRegular datatypeMap concreteStrictOntology := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. StructurallyValid
  · intro ax hax
    simp only [concreteStrictOntology, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl
    · refine ⟨⟨by decide, Or.inr (Or.inr (not_inReserved_of_head_u (by decide)))⟩,
        xsdInteger_inMap, by decide, ?_⟩
      intro f hf
      simp only [List.mem_singleton] at hf; subst hf
      have hdec : Datatypes.decodeLiteral ⟨"1", xsd "integer"⟩ =
          some (Datatypes.Value.integer 1) := by decide
      have hsup : supportedDatatype (xsd "integer") = true := by decide
      have happ : Datatypes.applicableFacet (xsd "integer") (xsd "minInclusive")
          (Datatypes.Value.integer 1) := by
        have hfind : Datatypes.findDatatype (xsd "integer") = some (.integer {}) := rfl
        have hord : (Datatypes.orderFacet (xsd "minInclusive")).isSome = true := by decide
        simp [Datatypes.applicableFacet, hfind, hord]
      exact ⟨⟨xsdInteger_inMap, ⟨Datatypes.Value.integer 1, hdec⟩⟩,
        ⟨hsup, ⟨Datatypes.Value.integer 1, hdec, happ⟩⟩⟩
    · exact ⟨⟨by decide, Or.inr (Or.inr (not_inReserved_of_head_u (by decide)))⟩,
        ⟨by decide, Or.inr (Or.inr (not_inReserved_of_head_u (by decide)))⟩⟩
    · refine ⟨by decide, ?_,
        ⟨by decide, Or.inr (Or.inr (not_inReserved_of_head_u (by decide)))⟩⟩
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        exact ⟨by decide, Or.inr (Or.inr (not_inReserved_of_head_u (by decide)))⟩
    · exact ⟨⟨by decide, Or.inr (Or.inr (not_inReserved_of_head_u (by decide)))⟩,
        ⟨by decide, Or.inr (Or.inr (not_inReserved_of_head_u (by decide)))⟩,
        ⟨by decide, Or.inr (Or.inr (not_inReserved_of_head_u (by decide)))⟩⟩
  -- 2. TopDataPropertyRestriction
  · intro ax hax
    simp only [concreteStrictOntology, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl
    · trivial
    · show "urn:example:age" ≠ topDataProperty; decide
    · trivial
    · exact ⟨trivial, trivial⟩
  -- 3. DatatypeRestrictions
  · refine ⟨?_, ?_⟩
    · intro dt ⟨ax, hax, hocc⟩
      simp only [concreteStrictOntology, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl | rfl
      · simp only [DatatypeOccursInAxiom, DatatypeOccursInDataRange, List.mem_singleton] at hocc
        rcases hocc with rfl | rfl | ⟨_, rfl, rfl⟩
        · refine Or.inr (Or.inr ⟨by decide, fun hm => by
            have hs := supported_of_inOWL2DatatypeMap hm; revert hs; decide, ?_⟩)
          refine ⟨_, List.mem_cons_self .., fun dr' hdr' => ?_⟩
          simp [concreteStrictOntology] at hdr'; exact hdr'
        · refine Or.inr (Or.inl ⟨by decide, xsdInteger_inMap, ?_⟩)
          rintro ⟨dr, hdr⟩; simp [concreteStrictOntology, xsd] at hdr
        · refine Or.inr (Or.inl ⟨by decide, xsdInteger_inMap, ?_⟩)
          rintro ⟨dr, hdr⟩; simp [concreteStrictOntology, xsd] at hdr
      · simp only [DatatypeOccursInAxiom, DatatypeOccursInDataRange] at hocc; subst hocc
        refine Or.inr (Or.inr ⟨by decide, fun hm => by
          have hs := supported_of_inOWL2DatatypeMap hm; revert hs; decide, ?_⟩)
        refine ⟨_, List.mem_cons_self .., fun dr' hdr' => ?_⟩
        simp [concreteStrictOntology] at hdr'; exact hdr'
      · simp [DatatypeOccursInAxiom] at hocc
      · simp [DatatypeOccursInAxiom, DatatypeOccursInClassExpr] at hocc
    · refine ⟨fun a b => a = xsd "integer" ∧ b = "urn:example:PosInt",
        fun dt ⟨h1, h2⟩ => by rw [h1] at h2; simp [xsd] at h2,
        fun a b c ⟨_, h2⟩ ⟨h3, _⟩ => by rw [h2] at h3; simp [xsd] at h3,
        ?_⟩
      intro dt dr hmem dt1 hocc
      simp only [concreteStrictOntology, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | h | h | h <;> try cases h
      simp only [DatatypeOccursInDataRange, List.mem_singleton] at hocc
      rcases hocc with rfl | ⟨_, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  -- 4. SimpleRoleRestrictions
  · intro ax hax
    simp only [concreteStrictOntology, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · refine ⟨trivial, ?_, trivial⟩
      intro r' hp hcomp
      obtain rfl := concreteStrict_rolePath_eq hp
      rcases hcomp with (h | h | h | h) | ⟨rs, hm, _⟩ | ⟨rs, hm, _⟩ | hm | hm
      · simp [topObjectProperty] at h
      · simp at h
      · simp [bottomObjectProperty] at h
      · simp at h
      · simp [concreteStrictOntology] at hm
      · simp [concreteStrictOntology, ObjectProperty.converse] at hm
      · simp [concreteStrictOntology] at hm
      · simp [concreteStrictOntology, ObjectProperty.converse] at hm
  -- 5. HierarchyRegular
  · let lt : ObjectProperty → ObjectProperty → Prop := fun r s =>
      (objPropIRI r = "urn:example:hasParent" ∨ objPropIRI r = "urn:example:hasBrother") ∧
      s = .named "urn:example:hasUncle"
    refine ⟨lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r ⟨hl, hr⟩; subst hr; simp [objPropIRI] at hl
    · intro r s t ⟨_, hs⟩ ⟨ht, _⟩; subst hs; simp [objPropIRI] at ht
    · intro r s; cases r <;> simp [lt, ObjectProperty.converse, objPropIRI]
    · intro r s ⟨hl, hr⟩ hp
      obtain rfl := concreteStrict_rolePath_eq hp
      subst hr; simp [objPropIRI] at hl
    · intro r s t hp hlt; rw [concreteStrict_rolePath_eq hp]; exact hlt
    · intro r s t hlt hp; rw [← concreteStrict_rolePath_eq hp]; exact hlt
    · intro rs s hm _
      simp only [concreteStrictOntology, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | ⟨rfl, rfl⟩ | h <;> try cases h
      refine Or.inr (Or.inr (Or.inl fun r hr => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr rfl, rfl⟩
  -- 6. AnonymousIndividualRestrictions
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro ax hax
      simp only [concreteStrictOntology, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl | rfl <;> trivial
    · intro x prev hw
      cases hw with
      | single he => obtain ⟨r, h | h⟩ := he <;> simp [concreteStrictOntology] at h
      | step _ he _ => obtain ⟨r, h | h⟩ := he <;> simp [concreteStrictOntology] at h
    · intro x y ax1 _ h1 _ hax1
      obtain ⟨r, h | h⟩ := hax1 <;> (subst h; simp [concreteStrictOntology] at h1)
    · intro x ⟨ax, hax, hocc⟩
      simp only [concreteStrictOntology, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl | rfl
      all_goals simp [AnonOccursInAxiom, AnonOccursInClassExpr] at hocc

theorem concreteStrictOntology_OWL2DL : OWL2DL datatypeMap concreteStrictOntology :=
  concreteStrictOntology_OWL2DLRegular.toOWL2DL

/-! ### 4. Negative Witnesses (One Per Restriction) -/

private abbrev ex (s : String) : IRI := "urn:example:" ++ s

/-! #### 4.1 Reserved Vocabulary (§2.4, §§5.1–5.6) -/

/-- Violates §5.1: `owl:Class` is in the reserved vocabulary and not `owl:Thing`/`owl:Nothing`. -/
theorem neg_reserved_class :
    ¬ OWL2DL datatypeMap [.subClassOf (.named (owlPrefix ++ "Class")) (.named (ex "A"))] := by
  intro h
  have hv := h.1 _ (List.mem_cons_self ..)
  rcases hv.1.2 with h1 | h2 | h3
  · simp [owlPrefix, thing] at h1
  · simp [owlPrefix, nothing] at h2
  · exact h3 (Or.inr (Or.inr (Or.inr (hasPrefix_append owlPrefix "Class"))))

/-- Violates §5.2: `owl:Thing` is in the reserved vocabulary and not a datatype. -/
theorem neg_reserved_datatype :
    ¬ OWL2DL datatypeMap [.dataPropertyRange (ex "d1") (.datatype thing)] := by
  intro h
  have hv := (h.1 _ (List.mem_cons_self ..)).2
  rcases hv.2 with h1 | h2 | h3
  · simp [thing, literalDatatype] at h1
  · simp [InOWL2DatatypeMap, owl2DatatypeMapIRIs, owlPrefix, xsdPrefix, rdfPrefix, thing] at h2
  · exact h3 (Or.inr (Or.inr (Or.inr (hasPrefix_append owlPrefix "Thing"))))

/-- Violates §5.3: `owl:Thing` is not allowed as an object property IRI. -/
theorem neg_reserved_objectProperty :
    ¬ OWL2DL datatypeMap [.subObjectProperty (.named thing) (.named (ex "p"))] := by
  intro h
  have hv := (h.1 _ (List.mem_cons_self ..)).1
  rcases hv.2 with h1 | h2 | h3
  · simp [thing, topObjectProperty] at h1
  · simp [thing, bottomObjectProperty] at h2
  · exact h3 (Or.inr (Or.inr (Or.inr (hasPrefix_append owlPrefix "Thing"))))

/-- Violates §5.4: `owl:Thing` is not allowed as a data property IRI. -/
theorem neg_reserved_dataProperty :
    ¬ OWL2DL datatypeMap [.subDataProperty thing (ex "d1")] := by
  intro h
  have hv := (h.1 _ (List.mem_cons_self ..)).1
  rcases hv.2 with h1 | h2 | h3
  · simp [thing, topDataProperty] at h1
  · simp [thing, bottomDataProperty] at h2
  · exact h3 (Or.inr (Or.inr (Or.inr (hasPrefix_append owlPrefix "Thing"))))

/-- Violates §5.6.1: `owl:Thing` is not allowed as a named individual IRI. -/
theorem neg_reserved_namedIndividual :
    ¬ OWL2DL datatypeMap [.classAssertion (.named (ex "A")) (.named thing)] := by
  intro h
  have hv := (h.1 _ (List.mem_cons_self ..)).2
  exact hv.2 (Or.inr (Or.inr (Or.inr (hasPrefix_append owlPrefix "Thing"))))

/-! #### 4.2 Literals, Facets, and `xsd:pattern` (§4, §5.7, §7.5, §9.4) -/

/-- Violates §5.7: `"abc"` is not in the lexical space of `xsd:integer`. -/
theorem neg_invalid_literal :
    ¬ OWL2DL datatypeMap [.dataAssertion (ex "d1") (.named (ex "a")) ⟨"abc", xsd "integer"⟩] := by
  intro h
  obtain ⟨v, hv⟩ := (h.1 _ (List.mem_cons_self ..)).2.2.2
  have hnone : Datatypes.decodeLiteral ⟨"abc", xsd "integer"⟩ = none := by decide
  change Datatypes.decodeLiteral _ = some v at hv
  rw [hnone] at hv; cases hv

/-- Violates §5.7 / §9.4 (example 17): defined datatypes have empty lexical spaces
and must not occur in literals. -/
theorem neg_literal_defined_datatype :
    ¬ OWL2DL datatypeMap
      [ .datatypeDefinition (ex "D") (.datatype (xsd "integer")),
        .dataAssertion (ex "d1") (.named (ex "a")) ⟨"1", ex "D"⟩ ] := by
  intro h
  have hv := (h.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2.1
  simp [InOWL2DatatypeMap, owl2DatatypeMapIRIs, owlPrefix, xsdPrefix, rdfPrefix, ex] at hv

/-- Violates §7.5 / §4.4: `xsd:boolean` supports no constraining facets. -/
theorem neg_invalid_facet :
    ¬ OWL2DL datatypeMap
      [.dataPropertyRange (ex "d1")
        (.restriction (xsd "boolean") [⟨xsd "minInclusive", ⟨"1", xsd "integer"⟩⟩])] := by
  intro h
  have hf := (h.1 _ (List.mem_cons_self ..)).2.2.2 _ (List.mem_cons_self ..)
  obtain ⟨_, v, hv, happ⟩ := hf.2
  have hdec : Datatypes.decodeLiteral ⟨"1", xsd "integer"⟩ =
      some (Datatypes.Value.integer 1) := by decide
  change Datatypes.decodeLiteral _ = some v at hv
  rw [hdec] at hv; cases hv
  simp [datatypeMap, Datatypes.applicableFacet, Datatypes.findDatatype, xsd] at happ

/-- Violates §9.4 / §7.5 (example 16): defined datatypes must not occur in
`DatatypeRestriction`. -/
theorem neg_restriction_on_defined_datatype :
    ¬ OWL2DL datatypeMap
      [ .datatypeDefinition (ex "D") (.datatype (xsd "integer")),
        .dataPropertyRange (ex "d1")
          (.restriction (ex "D") [⟨xsd "minInclusive", ⟨"1", xsd "integer"⟩⟩]) ] := by
  intro h
  have hv := (h.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.1
  simp [InOWL2DatatypeMap, owl2DatatypeMapIRIs, owlPrefix, xsdPrefix, rdfPrefix, ex] at hv

/-- Violates §7.5 / §4.3: `rdf:langRange` is not in the facet space of `xsd:string`
(only `rdf:PlainLiteral`). -/
theorem neg_invalid_facet_langRange_on_string :
    ¬ OWL2DL datatypeMap
      [.dataPropertyRange (ex "d1")
        (.restriction (xsd "string") [⟨rdf "langRange", ⟨"en", xsd "string"⟩⟩])] := by
  intro h
  have hf := (h.1 _ (List.mem_cons_self ..)).2.2.2 _ (List.mem_cons_self ..)
  obtain ⟨_, v, hv, happ⟩ := hf.2
  have hdec : Datatypes.decodeLiteral ⟨"en", xsd "string"⟩ =
      some (.plainLiteral "en" "") := by decide
  change Datatypes.decodeLiteral _ = some v at hv
  rw [hdec] at hv; cases hv
  simp [datatypeMap, Datatypes.applicableFacet, Datatypes.findDatatype,
    Datatypes.owlRational, Datatypes.owlReal, xsd, rdf] at happ

/-- Violates §7.5 / XSD 1.1 Appendix G: any malformed `xsd:pattern` regex
(`parseCompleteRegex pat = none`) is not in the facet space of `xsd:string`. -/
theorem neg_invalid_pattern {pat : String} (hbad : Datatypes.parseCompleteRegex pat = none) :
    ¬ OWL2DL datatypeMap
      [.dataPropertyRange (ex "d1")
        (.restriction (xsd "string") [⟨xsd "pattern", ⟨pat, xsd "string"⟩⟩])] := by
  intro h
  have hf := (h.1 _ (List.mem_cons_self ..)).2.2.2 _ (List.mem_cons_self ..)
  obtain ⟨_, v, hv, happ⟩ := hf.2
  have hfind : Datatypes.findDatatype (xsd "string") = some (.str .string) := rfl
  change Datatypes.decodeLiteral _ = some v at hv
  simp only [Datatypes.decodeLiteral, hfind, Option.bind_some, Datatypes.Datatype.parse,
    Option.ite_none_right_eq_some, Option.some.injEq] at hv
  obtain ⟨_, rfl⟩ := hv
  simp [datatypeMap, Datatypes.applicableFacet, hfind, hbad] at happ

/-! #### 4.3 Grammar Arities (§§7–9, §13.2) -/

/-- Violates §7.4: `DataOneOf` requires at least 1 literal. -/
theorem neg_arity_dataOneOf :
    ¬ OWL2DL datatypeMap [.dataPropertyRange (ex "d1") (.oneOf [])] := by
  intro h; exact (h.1 _ (List.mem_cons_self ..)).2.1 rfl

/-- Violates §7.5: `DatatypeRestriction` requires at least 1 facet pair. -/
theorem neg_arity_datatypeRestriction :
    ¬ OWL2DL datatypeMap [.dataPropertyRange (ex "d1") (.restriction (xsd "integer") [])] := by
  intro h; exact (h.1 _ (List.mem_cons_self ..)).2.2.1 rfl

/-- Violates §8.1.4: `ObjectOneOf` requires at least 1 individual. -/
theorem neg_arity_objectOneOf :
    ¬ OWL2DL datatypeMap [.subClassOf (.named (ex "A")) (.oneOf [])] := by
  intro h; exact (h.1 _ (List.mem_cons_self ..)).2.1 rfl

/-- Violates §9.1.2: `EquivalentClasses` requires at least 2 class expressions. -/
theorem neg_arity_equivalentClasses :
    ¬ OWL2DL datatypeMap [.equivalentClasses [.named (ex "A")]] := by
  intro h; have hl := (h.1 _ (List.mem_cons_self ..)).1; simp at hl

/-- Violates §9.1.3: `DisjointClasses` requires at least 2 class expressions. -/
theorem neg_arity_disjointClasses :
    ¬ OWL2DL datatypeMap [.disjointClasses [.named (ex "A")]] := by
  intro h; have hl := (h.1 _ (List.mem_cons_self ..)).1; simp at hl

/-- Violates §9.1.4 (example 15): `DisjointUnion` requires at least 2 class expressions. -/
theorem neg_arity_disjointUnion :
    ¬ OWL2DL datatypeMap [.disjointUnion (ex "C") [.named (ex "A")]] := by
  intro h; have hl := (h.1 _ (List.mem_cons_self ..)).2.1; simp at hl

/-- Violates §9.2.1: `ObjectPropertyChain` requires at least 2 property expressions. -/
theorem neg_arity_objectPropertyChain :
    ¬ OWL2DL datatypeMap [.subObjectPropertyChain [.named (ex "p")] (.named (ex "q"))] := by
  intro h; have hl := (h.1 _ (List.mem_cons_self ..)).1; simp at hl

/-- Violates §9.2.2: `EquivalentObjectProperties` requires at least 2 properties. -/
theorem neg_arity_equivalentObjectProperties :
    ¬ OWL2DL datatypeMap [.equivalentObjectProperties [.named (ex "p")]] := by
  intro h; have hl := (h.1 _ (List.mem_cons_self ..)).1; simp at hl

/-- Violates §9.2.3: `DisjointObjectProperties` requires at least 2 properties. -/
theorem neg_arity_disjointObjectProperties :
    ¬ OWL2DL datatypeMap [.disjointObjectProperties [.named (ex "p")]] := by
  intro h; have hl := (h.1 _ (List.mem_cons_self ..)).1; simp at hl

/-- Violates §9.3.2: `EquivalentDataProperties` requires at least 2 properties. -/
theorem neg_arity_equivalentDataProperties :
    ¬ OWL2DL datatypeMap [.equivalentDataProperties [ex "d1"]] := by
  intro h; have hl := (h.1 _ (List.mem_cons_self ..)).1; simp at hl

/-- Violates §9.3.3: `DisjointDataProperties` requires at least 2 properties. -/
theorem neg_arity_disjointDataProperties :
    ¬ OWL2DL datatypeMap [.disjointDataProperties [ex "d1"]] := by
  intro h; have hl := (h.1 _ (List.mem_cons_self ..)).1; simp at hl

/-- Violates §9.5: `HasKey` requires at least one object or data property expression. -/
theorem neg_arity_hasKey :
    ¬ OWL2DL datatypeMap [.hasKey (.named (ex "A")) [] []] := by
  intro h
  rcases (h.1 _ (List.mem_cons_self ..)).2.1 with h1 | h2
  · exact h1 rfl
  · exact h2 rfl

/-- Violates §9.6.1: `SameIndividual` requires at least 2 individuals. -/
theorem neg_arity_sameIndividuals :
    ¬ OWL2DL datatypeMap [.sameIndividuals [.named (ex "a")]] := by
  intro h; have hl := (h.1 _ (List.mem_cons_self ..)).1; simp at hl

/-- Violates §9.6.2: `DifferentIndividuals` requires at least 2 individuals. -/
theorem neg_arity_differentIndividuals :
    ¬ OWL2DL datatypeMap [.differentIndividuals [.named (ex "a")]] := by
  intro h; have hl := (h.1 _ (List.mem_cons_self ..)).1; simp at hl

/-! #### 4.4 §11.2.1 Restriction on `owl:topDataProperty` -/

/-- Violates §11.2.1: `owl:topDataProperty` as subproperty of `SubDataPropertyOf`. -/
theorem neg_topDataProperty_sub :
    ¬ OWL2DL datatypeMap [.subDataProperty topDataProperty (ex "d1")] := by
  intro h; exact h.2.1 _ (List.mem_cons_self ..) rfl

/-- Violates §11.2.1 (example 08): `owl:topDataProperty` in a class expression. -/
theorem neg_topDataProperty_in_class :
    ¬ OWL2DL datatypeMap
      [.subClassOf (.named (ex "A")) (.dataSome topDataProperty (.datatype (xsd "string")))] := by
  intro h; exact (h.2.1 _ (List.mem_cons_self ..)).2 rfl

/-! #### 4.5 §11.2.2 Restrictions on Datatypes -/

/-- Violates §11.2.2 bullet 1 (example 27): non-builtin datatype `:D` occurs without
a `DatatypeDefinition`. -/
theorem neg_datatype_undefined :
    ¬ OWL2DL datatypeMap [.dataPropertyRange (ex "d1") (.datatype (ex "D"))] := by
  intro h
  have hdt := h.2.2.1.1 (ex "D") ⟨_, List.mem_cons_self .., rfl⟩
  rcases hdt with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, ⟨dr, hdr, _⟩⟩
  · simp [ex, literalDatatype] at h1
  · simp [InOWL2DatatypeMap, owl2DatatypeMapIRIs, owlPrefix, xsdPrefix, rdfPrefix, ex] at h2
  · simp at hdr

/-- Violates §11.2.2 bullet 1: redefining a built-in datatype (`xsd:integer`). -/
theorem neg_datatype_redefine_builtin :
    ¬ OWL2DL datatypeMap [.datatypeDefinition (xsd "integer") (.datatype (xsd "decimal"))] := by
  intro h
  have hdt := h.2.2.1.1 (xsd "integer") ⟨_, List.mem_cons_self .., Or.inl rfl⟩
  rcases hdt with ⟨h1, _, _⟩ | ⟨_, _, hnd⟩ | ⟨_, hnb, _⟩
  · simp [xsd, literalDatatype] at h1
  · exact hnd ⟨_, List.mem_cons_self ..⟩
  · exact hnb xsdInteger_inMap

/-- Violates §11.2.2 bullet 1: redefining `rdfs:Literal`. -/
theorem neg_datatype_redefine_literal :
    ¬ OWL2DL datatypeMap [.datatypeDefinition literalDatatype (.datatype (xsd "string"))] := by
  intro h
  have hdt := h.2.2.1.1 literalDatatype ⟨_, List.mem_cons_self .., Or.inl rfl⟩
  rcases hdt with ⟨_, _, hnd⟩ | ⟨hne, _, _⟩ | ⟨hne, _, _⟩
  · exact hnd ⟨_, List.mem_cons_self ..⟩
  · exact hne rfl
  · exact hne rfl

/-- Violates §11.2.2 bullet 1: two distinct `DatatypeDefinition` axioms for `:D`. -/
theorem neg_datatype_two_distinct_defs :
    ¬ OWL2DL datatypeMap
      [ .datatypeDefinition (ex "D") (.datatype (xsd "integer")),
        .datatypeDefinition (ex "D") (.datatype (xsd "string")) ] := by
  intro h
  have hdt := h.2.2.1.1 (ex "D") ⟨_, List.mem_cons_self .., Or.inl rfl⟩
  rcases hdt with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, ⟨dr, _, huniq⟩⟩
  · simp [ex, literalDatatype] at h1
  · simp [InOWL2DatatypeMap, owl2DatatypeMapIRIs, owlPrefix, xsdPrefix, rdfPrefix, ex] at h2
  · have e1 := huniq _ (List.mem_cons_self ..)
    have e2 := huniq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [← e1] at e2
    simp [xsd] at e2

/-- Violates §11.2.2 bullet 2: cyclic datatype definitions `:D1 ≡ :D2`, `:D2 ≡ :D1`. -/
theorem neg_datatype_cyclic :
    ¬ OWL2DL datatypeMap
      [ .datatypeDefinition (ex "D1") (.datatype (ex "D2")),
        .datatypeDefinition (ex "D2") (.datatype (ex "D1")) ] := by
  intro h
  obtain ⟨lt, hirr, htr, hdef⟩ := h.2.2.1.2
  have h1 : lt (ex "D2") (ex "D1") := hdef _ _ (List.mem_cons_self ..) _ rfl
  have h2 : lt (ex "D1") (ex "D2") :=
    hdef _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ rfl
  exact hirr _ (htr _ _ _ h1 h2)

/-! #### 4.6 §11.2.3 Restriction on Simple Roles -/

/-- Violates §11.2.3: `owl:topObjectProperty` is composite and forbidden in `ObjectHasSelf`. -/
theorem neg_simple_topObjectProperty_self :
    ¬ OWL2DL datatypeMap
      [.subClassOf (.named (ex "A")) (.objectSelf (.named topObjectProperty))] := by
  intro h
  have hsim := (h.2.2.2.1 _ (List.mem_cons_self ..)).2
  exact hsim _ (.refl _) (Or.inl (Or.inl rfl))

/-- Violates §11.2.3 (example 07): `owl:bottomObjectProperty` is composite and
forbidden in `ObjectMaxCardinality`. -/
theorem neg_simple_bottomObjectProperty_max :
    ¬ OWL2DL datatypeMap
      [.subClassOf (.named (ex "A"))
        (.objectMax 1 (.named bottomObjectProperty) (.named thing))] := by
  intro h
  have hsim := (h.2.2.2.1 _ (List.mem_cons_self ..)).2.1
  exact hsim _ (.refl _) (Or.inl (Or.inr (Or.inr (Or.inl rfl))))

/-- Violates §11.2.3: superproperty of a transitive role is not simple, so
forbidden in `FunctionalObjectProperty`. -/
theorem neg_simple_transitive_subrole :
    ¬ OWL2DL datatypeMap
      [ .transitiveObjectProperty (.named (ex "p")),
        .subObjectProperty (.named (ex "p")) (.named (ex "q")),
        .functionalObjectProperty (.named (ex "q")) ] := by
  intro h
  let o : Ontology :=
    [ .transitiveObjectProperty (.named (ex "p")),
      .subObjectProperty (.named (ex "p")) (.named (ex "q")),
      .functionalObjectProperty (.named (ex "q")) ]
  change OWL2DL datatypeMap o at h
  have hsim := h.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hpath : RolePath o (.named (ex "p")) (.named (ex "q")) :=
    .step (.sub (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hcomp : Composite o (.named (ex "p")) :=
    Or.inr (Or.inr (Or.inr (Or.inl (List.mem_cons_self ..))))
  exact hsim _ hpath hcomp

/-- Violates §11.2.3: role defined by a property chain is not simple, so
forbidden in `IrreflexiveObjectProperty`. -/
theorem neg_simple_chain_irreflexive :
    ¬ OWL2DL datatypeMap
      [ .subObjectPropertyChain [.named (ex "p"), .named (ex "q")] (.named (ex "r")),
        .irreflexiveObjectProperty (.named (ex "r")) ] := by
  intro h
  let o : Ontology :=
    [ .subObjectPropertyChain [.named (ex "p"), .named (ex "q")] (.named (ex "r")),
      .irreflexiveObjectProperty (.named (ex "r")) ]
  change OWL2DL datatypeMap o at h
  have hsim := h.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hcomp : Composite o (.named (ex "r")) :=
    Or.inr (Or.inl ⟨[.named (ex "p"), .named (ex "q")], List.mem_cons_self .., by decide⟩)
  exact hsim _ (.refl _) hcomp

/-! #### 4.7 §11.2.4 Restriction on the Property Hierarchy -/

/-- W3C §11.2 printed invalid chain-cycle example:
`SubObjectPropertyOf( ObjectPropertyChain( a:hasFather a:hasBrother ) a:hasUncle )`
`SubObjectPropertyOf( ObjectPropertyChain( a:hasChild a:hasUncle ) a:hasBrother )`. -/
theorem neg_hierarchy_w3c_printed_cycle :
    ¬ OWL2DL datatypeMap
      [ .subObjectPropertyChain [.named (ex "hasFather"), .named (ex "hasBrother")]
          (.named (ex "hasUncle")),
        .subObjectPropertyChain [.named (ex "hasChild"), .named (ex "hasUncle")]
          (.named (ex "hasBrother")) ] := by
  intro h
  obtain ⟨lt, hirr, htr, _, _, hch⟩ := h.2.2.2.2.1
  have hc1 := hch _ _ (List.mem_cons_self ..) (by decide)
  have hc2 := hch _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)
  have h1 : lt (.named (ex "hasBrother")) (.named (ex "hasUncle")) := by
    rcases hc1 with h | h | h | ⟨t, h, _⟩ | ⟨init, h, _⟩
    · simp [ex, topObjectProperty] at h
    · simp [ex] at h
    · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · simp [ex] at h
    · cases init with
      | nil => simp at h
      | cons a rest =>
        cases rest with
        | nil => simp [ex] at h
        | cons _ _ => simp at h
  have h2 : lt (.named (ex "hasUncle")) (.named (ex "hasBrother")) := by
    rcases hc2 with h | h | h | ⟨t, h, _⟩ | ⟨init, h, _⟩
    · simp [ex, topObjectProperty] at h
    · simp [ex] at h
    · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · simp [ex] at h
    · cases init with
      | nil => simp at h
      | cons a rest =>
        cases rest with
        | nil => simp [ex] at h
        | cons _ _ => simp at h
  exact hirr _ (htr _ _ _ h1 h2)

/-- Violates §11.2.4 bullet 2: `OPE1 < OPE2` while `OPE2 →* OPE1`. -/
theorem neg_hierarchy_order_vs_rolePath :
    ¬ OWL2DL datatypeMap
      [ .subObjectPropertyChain [.named (ex "p"), .named (ex "q")] (.named (ex "r")),
        .subObjectProperty (.named (ex "r")) (.named (ex "p")) ] := by
  intro h
  obtain ⟨lt, _, _, _, hnp, hch⟩ := h.2.2.2.2.1
  have hc := hch _ _ (List.mem_cons_self ..) (by decide)
  have hlt : lt (.named (ex "p")) (.named (ex "r")) := by
    rcases hc with h | h | h | ⟨t, h, _⟩ | ⟨init, h, _⟩
    · simp [ex, topObjectProperty] at h
    · simp [ex] at h
    · exact h _ (List.mem_cons_self ..)
    · simp [ex] at h
    · cases init with
      | nil => simp at h
      | cons a rest =>
        cases rest with
        | nil => simp [ex] at h
        | cons _ _ => simp at h
  exact hnp _ _ hlt (.step (.sub (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

/-! #### 4.8 §11.2.5 Restrictions on Anonymous Individuals -/

/-- Violates §11.2.5 bullet 1: anonymous individual in `SameIndividual`. -/
theorem neg_anon_sameIndividual :
    ¬ OWL2DL datatypeMap [.sameIndividuals [.anonymous "doc" "x", .named (ex "a")]] := by
  intro h
  exact h.2.2.2.2.2.1 _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) trivial

/-- Violates §11.2.5 bullet 2: anonymous individual in `ObjectHasValue`. -/
theorem neg_anon_objectHasValue :
    ¬ OWL2DL datatypeMap
      [.subClassOf (.named (ex "A")) (.objectValue (.named (ex "p")) (.anonymous "doc" "x"))] := by
  intro h
  exact (h.2.2.2.2.2.1 _ (List.mem_cons_self ..)).2 trivial

/-- Violates §11.2.5 bullet 3a: self-loop on an anonymous individual. -/
theorem neg_anon_self_loop :
    ¬ OWL2DL datatypeMap
      [.objectAssertion (.named (ex "p")) (.anonymous "doc" "x") (.anonymous "doc" "x")] := by
  intro h
  let o : Ontology :=
    [.objectAssertion (.named (ex "p")) (.anonymous "doc" "x") (.anonymous "doc" "x")]
  change OWL2DL datatypeMap o at h
  have hedge : AnonEdge o ("doc", "x") ("doc", "x") :=
    ⟨.named (ex "p"), Or.inl (List.mem_cons_self ..)⟩
  exact h.2.2.2.2.2.2.1 ("doc", "x") ("doc", "x") (.single hedge)

/-- W3C §11.2 printed invalid 3-cycle of anonymous individuals:
`ObjectPropertyAssertion( a:hasSibling _:b1 _:b2 )`
`ObjectPropertyAssertion( a:hasSibling _:b2 _:b3 )`
`ObjectPropertyAssertion( a:hasSibling _:b3 _:b1 )`. -/
theorem neg_anon_w3c_printed_cycle :
    ¬ OWL2DL datatypeMap
      [ .objectAssertion (.named (ex "hasSibling")) (.anonymous "doc" "b1") (.anonymous "doc" "b2"),
        .objectAssertion (.named (ex "hasSibling")) (.anonymous "doc" "b2") (.anonymous "doc" "b3"),
        .objectAssertion (.named (ex "hasSibling")) (.anonymous "doc" "b3")
          (.anonymous "doc" "b1") ] := by
  intro h
  let o : Ontology :=
    [ .objectAssertion (.named (ex "hasSibling")) (.anonymous "doc" "b1") (.anonymous "doc" "b2"),
      .objectAssertion (.named (ex "hasSibling")) (.anonymous "doc" "b2") (.anonymous "doc" "b3"),
      .objectAssertion (.named (ex "hasSibling")) (.anonymous "doc" "b3")
        (.anonymous "doc" "b1") ]
  change OWL2DL datatypeMap o at h
  have e12 : AnonEdge o ("doc", "b1") ("doc", "b2") :=
    ⟨.named (ex "hasSibling"), Or.inl (List.mem_cons_self ..)⟩
  have e23 : AnonEdge o ("doc", "b2") ("doc", "b3") :=
    ⟨.named (ex "hasSibling"), Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
  have e31 : AnonEdge o ("doc", "b3") ("doc", "b1") :=
    ⟨.named (ex "hasSibling"),
      Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩
  have w1 : AnonWalk o ("doc", "b1") ("doc", "b1") ("doc", "b2") := .single e12
  have w2 : AnonWalk o ("doc", "b1") ("doc", "b2") ("doc", "b3") := .step w1 e23 (by decide)
  have w3 : AnonWalk o ("doc", "b1") ("doc", "b3") ("doc", "b1") := .step w2 e31 (by decide)
  exact h.2.2.2.2.2.2.1 ("doc", "b1") ("doc", "b3") w3

/-- W3C §11.2 printed invalid parallel-edge example:
`ObjectPropertyAssertion( a:hasChild _:b1 _:b2 )`
`ObjectPropertyAssertion( a:hasDaughter _:b1 _:b2 )`. -/
theorem neg_anon_w3c_printed_parallel_edges :
    ¬ OWL2DL datatypeMap
      [ .objectAssertion (.named (ex "hasChild")) (.anonymous "doc" "b1") (.anonymous "doc" "b2"),
        .objectAssertion (.named (ex "hasDaughter")) (.anonymous "doc" "b1")
          (.anonymous "doc" "b2") ] := by
  intro h
  have heq := h.2.2.2.2.2.2.2.1 ("doc", "b1") ("doc", "b2") _ _
    (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    ⟨.named (ex "hasChild"), Or.inl rfl⟩
    ⟨.named (ex "hasDaughter"), Or.inl rfl⟩
  simp [ex] at heq

/-- Violates §11.2.5 bullet 3c (example 14): isolated anonymous individual linked
to two named individuals. -/
theorem neg_anon_isolated_two_named :
    ¬ OWL2DL datatypeMap
      [ .objectAssertion (.named (ex "p")) (.named (ex "a")) (.anonymous "doc" "x"),
        .objectAssertion (.named (ex "p")) (.anonymous "doc" "x") (.named (ex "b")) ] := by
  intro h
  let o : Ontology :=
    [ .objectAssertion (.named (ex "p")) (.named (ex "a")) (.anonymous "doc" "x"),
      .objectAssertion (.named (ex "p")) (.anonymous "doc" "x") (.named (ex "b")) ]
  change OWL2DL datatypeMap o at h
  have hocc : AnonOccursIn ("doc", "x") o :=
    ⟨.objectAssertion (.named (ex "p")) (.named (ex "a")) (.anonymous "doc" "x"),
      List.mem_cons_self .., Or.inr rfl⟩
  obtain ⟨y, hconn, hlink⟩ := h.2.2.2.2.2.2.2.2 ("doc", "x") hocc
  have hy : y = ("doc", "x") := by
    induction hconn with
    | refl => rfl
    | step _ he _ => obtain ⟨r, hm | hm⟩ := he <;> simp [o] at hm
  subst hy
  have heq := hlink _ _ (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    ⟨.named (ex "p"), ex "a", Or.inr rfl⟩ ⟨.named (ex "p"), ex "b", Or.inl rfl⟩
  simp at heq

/-- Note on the W3C §11.2 printed example (`_:a1` connected to `a:Francis`, `a:Meg`,
`a:Chris`, `a:Stewie`): `_:a1` is an isolated tree in `F` with four named-individual
links, so it violates the third bullet printed immediately above it in §11.2. -/
theorem neg_anon_w3c_printed_a1_four_named :
    ¬ OWL2DL datatypeMap
      [ .objectAssertion (.named (ex "hasChild")) (.named (ex "Francis")) (.anonymous "doc" "a1"),
        .objectAssertion (.named (ex "hasChild")) (.anonymous "doc" "a1") (.named (ex "Meg")),
        .objectAssertion (.named (ex "hasChild")) (.anonymous "doc" "a1") (.named (ex "Chris")),
        .objectAssertion (.named (ex "hasChild")) (.anonymous "doc" "a1")
          (.named (ex "Stewie")) ] := by
  intro h
  let o : Ontology :=
    [ .objectAssertion (.named (ex "hasChild")) (.named (ex "Francis")) (.anonymous "doc" "a1"),
      .objectAssertion (.named (ex "hasChild")) (.anonymous "doc" "a1") (.named (ex "Meg")),
      .objectAssertion (.named (ex "hasChild")) (.anonymous "doc" "a1") (.named (ex "Chris")),
      .objectAssertion (.named (ex "hasChild")) (.anonymous "doc" "a1")
        (.named (ex "Stewie")) ]
  change OWL2DL datatypeMap o at h
  have hocc : AnonOccursIn ("doc", "a1") o :=
    ⟨.objectAssertion (.named (ex "hasChild")) (.named (ex "Francis")) (.anonymous "doc" "a1"),
      List.mem_cons_self .., Or.inr rfl⟩
  obtain ⟨y, hconn, hlink⟩ := h.2.2.2.2.2.2.2.2 ("doc", "a1") hocc
  have hy : y = ("doc", "a1") := by
    induction hconn with
    | refl => rfl
    | step _ he _ => obtain ⟨r, hm | hm⟩ := he <;> simp [o] at hm
  subst hy
  have heq := hlink _ _ (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    ⟨.named (ex "hasChild"), ex "Francis", Or.inr rfl⟩
    ⟨.named (ex "hasChild"), ex "Meg", Or.inl rfl⟩
  simp at heq

/-! ### 5. Boundary Witnesses (Literal vs Regular, and W3C vs Strict Checker) -/

private abbrev eOrg (s : String) : IRI := "http://e.org/#" ++ s

private theorem not_hasPrefix_of_get?_ne {p s : IRI} {i : Nat} {cp cs : Char}
    (hp : p.toList[i]? = some cp) (hs : s.toList[i]? = some cs) (hne : cp ≠ cs) :
    ¬ HasPrefix p s := by
  rintro ⟨t, ht⟩
  have hlen : i < p.toList.length :=
    Nat.lt_of_not_ge fun h => by
      have hnone : p.toList[i]? = none := List.getElem?_eq_none h
      rw [hnone] at hp; cases hp
  rw [← ht, List.getElem?_append_left hlen, hp] at hs
  injection hs with heq
  exact hne heq

private theorem not_inReserved_eOrg (s : String) : ¬ InReservedVocabulary (eOrg s) := by
  have hne : ('w' : Char) ≠ 'e' := by decide
  have hs : (eOrg s).toList[7]? = some 'e' := by
    simp [eOrg, String.toList_append]
  rintro (h | h | h | h)
  · exact not_hasPrefix_of_get?_ne (p := rdfPrefix) (i := 7) (by decide) hs hne h
  · exact not_hasPrefix_of_get?_ne (p := rdfsPrefix) (i := 7) (by decide) hs hne h
  · exact not_hasPrefix_of_get?_ne (p := xsdPrefix) (i := 7) (by decide) hs hne h
  · exact not_hasPrefix_of_get?_ne (p := owlPrefix) (i := 7) (by decide) hs hne h

private theorem eOrg_ne_empty (s : String) : eOrg s ≠ "" := by
  intro h
  have := congrArg String.length h
  simp [eOrg] at this

private theorem validObjPropIRI_eOrg (s : String) : ValidObjectPropertyIRI (eOrg s) :=
  ⟨eOrg_ne_empty s, Or.inr (Or.inr (not_inReserved_eOrg s))⟩

private theorem validClassIRI_eOrg (s : String) : ValidClassIRI (eOrg s) :=
  ⟨eOrg_ne_empty s, Or.inr (Or.inr (not_inReserved_eOrg s))⟩

private theorem validNamedIndiv_eOrg (s : String) : ValidIndividual (.named (eOrg s)) :=
  ⟨eOrg_ne_empty s, not_inReserved_eOrg s⟩

/-- Example 06 (`06_mixed_cycle.ofn`): a role hierarchy alternating property chains and plain
inclusions. It satisfies the literal W3C §11.2 condition (`OWL2DL`), yet is not regular
(`¬ OWL2DLRegular`). -/
def ex06MixedCycle : Ontology :=
  [ .subObjectPropertyChain [.named (eOrg "p"), .named (eOrg "r"), .named (eOrg "q")]
      (.named (eOrg "s")),
    .subObjectProperty (.named (eOrg "s")) (.named (eOrg "t")),
    .subObjectPropertyChain [.named (eOrg "p"), .named (eOrg "t"), .named (eOrg "q")]
      (.named (eOrg "u")),
    .subObjectProperty (.named (eOrg "u")) (.named (eOrg "r")) ]

private theorem ex06_roleStep_cases {a b : ObjectProperty}
    (hs : RoleStep ex06MixedCycle a b) :
    (a = .named (eOrg "s") ∧ b = .named (eOrg "t")) ∨
    (a = .inverse (eOrg "s") ∧ b = .inverse (eOrg "t")) ∨
    (a = .named (eOrg "u") ∧ b = .named (eOrg "r")) ∨
    (a = .inverse (eOrg "u") ∧ b = .inverse (eOrg "r")) := by
  induction hs with
  | sub hm =>
    simp only [ex06MixedCycle, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ <;> try cases h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | equiv hm _ _ => simp [ex06MixedCycle] at hm
  | invLR hm => simp [ex06MixedCycle] at hm
  | invRL hm => simp [ex06MixedCycle] at hm
  | symm hm => simp [ex06MixedCycle] at hm
  | conv _ ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

private theorem ex06_rolePath_cases {a b : ObjectProperty}
    (hp : RolePath ex06MixedCycle a b) :
    a = b ∨ RoleStep ex06MixedCycle a b := by
  induction hp with
  | refl _ => exact Or.inl rfl
  | step hs => exact Or.inr hs
  | trans _ _ ih1 ih2 =>
    rcases ih1 with rfl | h1
    · exact ih2
    · rcases ih2 with rfl | h2
      · exact Or.inr h1
      · exfalso
        rcases ex06_roleStep_cases h1 with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;>
        rcases ex06_roleStep_cases h2 with ⟨hb', _⟩ | ⟨hb', _⟩ | ⟨hb', _⟩ | ⟨hb', _⟩ <;>
        (rw [hb] at hb'; simp [eOrg] at hb')

/-- `ex06MixedCycle` satisfies the literal W3C OWL 2 DL specification (`OWL2DL datatypeMap`). -/
theorem ex06MixedCycle_OWL2DL : OWL2DL datatypeMap ex06MixedCycle := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ax hax
    simp only [ex06MixedCycle, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_, validObjPropIRI_eOrg "s"⟩
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact validObjPropIRI_eOrg _
    · exact ⟨validObjPropIRI_eOrg "s", validObjPropIRI_eOrg "t"⟩
    · refine ⟨by decide, ?_, validObjPropIRI_eOrg "u"⟩
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact validObjPropIRI_eOrg _
    · exact ⟨validObjPropIRI_eOrg "u", validObjPropIRI_eOrg "r"⟩
  · intro ax hax
    simp only [ex06MixedCycle, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl <;> trivial
  · refine ⟨?_, fun _ _ => False, fun _ h => h, fun _ _ _ h _ => h, ?_⟩
    · intro dt ⟨ax, hax, hocc⟩
      simp only [ex06MixedCycle, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl | rfl <;> exact nomatch hocc
    · intro dt dr hmem; simp [ex06MixedCycle] at hmem
  · intro ax hax
    simp only [ex06MixedCycle, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl <;> trivial
  · let lt : ObjectProperty → ObjectProperty → Prop := fun a b =>
      ((objPropIRI a = eOrg "p" ∨ objPropIRI a = eOrg "r" ∨ objPropIRI a = eOrg "q") ∧
        b = .named (eOrg "s")) ∨
      ((objPropIRI a = eOrg "p" ∨ objPropIRI a = eOrg "t" ∨ objPropIRI a = eOrg "q") ∧
        b = .named (eOrg "u"))
    refine ⟨lt, ?_, ?_, ?_, ?_, ?_⟩
    · intro a hlt
      rcases hlt with ⟨hl, rfl⟩ | ⟨hl, rfl⟩ <;> simp [objPropIRI, eOrg] at hl
    · intro a b c hab hbc
      rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases hbc with ⟨hl, _⟩ | ⟨hl, _⟩ <;> simp [objPropIRI, eOrg] at hl
    · intro a b
      cases a <;> simp [lt, ObjectProperty.converse, objPropIRI]
    · intro a b hlt hp
      rcases ex06_rolePath_cases hp with hba | hs
      · subst hba
        rcases hlt with ⟨hl, rfl⟩ | ⟨hl, rfl⟩ <;> simp [objPropIRI, eOrg] at hl
      · rcases hlt with ⟨hl, rfl⟩ | ⟨hl, rfl⟩ <;>
        rcases ex06_roleStep_cases hs with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp [objPropIRI, eOrg] at hl h1
    · intro rs b hmem _
      simp only [ex06MixedCycle, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩ | h <;> try cases h
      · refine Or.inr (Or.inr (Or.inl fun r hr => ?_))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact Or.inl ⟨Or.inl rfl, rfl⟩
        · exact Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩
        · exact Or.inl ⟨Or.inr (Or.inr rfl), rfl⟩
      · refine Or.inr (Or.inr (Or.inl fun r hr => ?_))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact Or.inr ⟨Or.inl rfl, rfl⟩
        · exact Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩
        · exact Or.inr ⟨Or.inr (Or.inr rfl), rfl⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro ax hax
      simp only [ex06MixedCycle, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl | rfl <;> trivial
    · intro x prev hw
      cases hw with
      | single he => obtain ⟨r, h | h⟩ := he <;> simp [ex06MixedCycle] at h
      | step _ he _ => obtain ⟨r, h | h⟩ := he <;> simp [ex06MixedCycle] at h
    · intro x y ax1 _ h1 _ hax1
      obtain ⟨r, h | h⟩ := hax1 <;> (subst h; simp [ex06MixedCycle] at h1)
    · intro x ⟨ax, hax, hocc⟩
      simp only [ex06MixedCycle, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl | rfl <;> exact nomatch hocc

/-- `ex06MixedCycle` does NOT satisfy `OWL2DLRegular datatypeMap`. -/
theorem ex06MixedCycle_not_OWL2DLRegular : ¬ OWL2DLRegular datatypeMap ex06MixedCycle := by
  intro h
  obtain ⟨lt, hirr, htr, _, _, _, hR, hch⟩ := h.2.2.2.2.1
  have h1 : lt (.named (eOrg "r")) (.named (eOrg "s")) := by
    have hc := hch [.named (eOrg "p"), .named (eOrg "r"), .named (eOrg "q")] (.named (eOrg "s"))
      (List.mem_cons_self ..) (by decide)
    rcases hc with htop | hsq | hall | hleft | hright
    · simp [topObjectProperty, eOrg] at htop
    · simp at hsq
    · exact hall _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · obtain ⟨_, hcons, _⟩ := hleft
      injection hcons with heq; simp [eOrg] at heq
    · obtain ⟨init, happ, _⟩ := hright
      have hlast := congrArg List.getLast? happ
      simp [eOrg] at hlast
  have h3 : lt (.named (eOrg "t")) (.named (eOrg "u")) := by
    have hc := hch [.named (eOrg "p"), .named (eOrg "t"), .named (eOrg "q")] (.named (eOrg "u"))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by decide)
    rcases hc with htop | hsq | hall | hleft | hright
    · simp [topObjectProperty, eOrg] at htop
    · simp at hsq
    · exact hall _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · obtain ⟨_, hcons, _⟩ := hleft
      injection hcons with heq; simp [eOrg] at heq
    · obtain ⟨init, happ, _⟩ := hright
      have hlast := congrArg List.getLast? happ
      simp [eOrg] at hlast
  have hs_t : RolePath ex06MixedCycle (.named (eOrg "s")) (.named (eOrg "t")) :=
    .step (.sub (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hu_r : RolePath ex06MixedCycle (.named (eOrg "u")) (.named (eOrg "r")) :=
    .step (.sub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  have hr_t : lt (.named (eOrg "r")) (.named (eOrg "t")) := hR _ _ _ h1 hs_t
  have hr_u : lt (.named (eOrg "r")) (.named (eOrg "u")) := htr _ _ _ hr_t h3
  have hr_r : lt (.named (eOrg "r")) (.named (eOrg "r")) := hR _ _ _ hr_u hu_r
  exact hirr _ hr_r

/-- Example 01 (`01_anon_two_named_on_nonroot.ofn`): an anonymous tree `_:x - _:y` where
`_:y` links to two named individuals `:a` and `:b`, while `_:x` has zero named links.
Valid under W3C §11.2 (`OWL2DLRegular`), though `checkStrictOWL2DL` refuses it. -/
def ex01AnonTwoNamedOnNonroot : Ontology :=
  [ .objectAssertion (.named (eOrg "p")) (.anonymous "doc" "x") (.anonymous "doc" "y"),
    .objectAssertion (.named (eOrg "p")) (.anonymous "doc" "y") (.named (eOrg "a")),
    .objectAssertion (.named (eOrg "p")) (.anonymous "doc" "y") (.named (eOrg "b")) ]

private theorem ex01_anonEdge_cases {u v : AnonId}
    (he : AnonEdge ex01AnonTwoNamedOnNonroot u v) :
    (u = ("doc", "x") ∧ v = ("doc", "y")) ∨ (u = ("doc", "y") ∧ v = ("doc", "x")) := by
  obtain ⟨r, hm | hm⟩ := he <;>
  (simp only [ex01AnonTwoNamedOnNonroot, List.mem_cons, List.not_mem_nil, or_false] at hm;
   rcases hm with h | h | h)
  · injection h with _ h1 h2; injection h1 with hx1 hx2; injection h2 with hy1 hy2
    exact Or.inl ⟨by cases u; simp_all, by cases v; simp_all⟩
  · simp at h
  · simp at h
  · injection h with _ h1 h2; injection h1 with hx1 hx2; injection h2 with hy1 hy2
    exact Or.inr ⟨by cases u; simp_all, by cases v; simp_all⟩
  · simp at h
  · simp at h

private theorem ex01_anonWalk_ne {s prev cur : AnonId}
    (hw : AnonWalk ex01AnonTwoNamedOnNonroot s prev cur) :
    (prev = ("doc", "x") ∧ cur = ("doc", "y") ∧ s = ("doc", "x")) ∨
    (prev = ("doc", "y") ∧ cur = ("doc", "x") ∧ s = ("doc", "y")) := by
  induction hw with
  | single he =>
    rcases ex01_anonEdge_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩
  | step _ he hne ih =>
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases ex01_anonEdge_cases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp at h1
    · exact (hne h2).elim
    · exact (hne h2).elim
    · simp at h1

/-- `ex01AnonTwoNamedOnNonroot` satisfies `OWL2DLRegular datatypeMap`. -/
theorem ex01AnonTwoNamedOnNonroot_OWL2DLRegular :
    OWL2DLRegular datatypeMap ex01AnonTwoNamedOnNonroot := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ax hax
    simp only [ex01AnonTwoNamedOnNonroot, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl
    · exact ⟨validObjPropIRI_eOrg "p", ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
    · exact ⟨validObjPropIRI_eOrg "p", ⟨by decide, by decide⟩, validNamedIndiv_eOrg "a"⟩
    · exact ⟨validObjPropIRI_eOrg "p", ⟨by decide, by decide⟩, validNamedIndiv_eOrg "b"⟩
  · intro ax hax
    simp only [ex01AnonTwoNamedOnNonroot, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl <;> trivial
  · refine ⟨?_, fun _ _ => False, fun _ h => h, fun _ _ _ h _ => h, ?_⟩
    · intro dt ⟨ax, hax, hocc⟩
      simp only [ex01AnonTwoNamedOnNonroot, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl <;> exact nomatch hocc
    · intro dt dr hmem; simp [ex01AnonTwoNamedOnNonroot] at hmem
  · intro ax hax
    simp only [ex01AnonTwoNamedOnNonroot, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl <;> trivial
  · refine ⟨fun _ _ => False, fun _ h => h, fun _ _ _ h _ => h, fun _ _ => Iff.rfl,
      fun _ _ h => h.elim, fun _ _ _ _ h => h, fun _ _ _ h _ => h, ?_⟩
    intro rs s hm; simp [ex01AnonTwoNamedOnNonroot] at hm
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro ax hax
      simp only [ex01AnonTwoNamedOnNonroot, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl <;> trivial
    · intro x prev hw
      rcases ex01_anonWalk_ne hw with ⟨_, hx1, hx2⟩ | ⟨_, hx1, hx2⟩ <;>
      (rw [hx1] at hx2; simp at hx2)
    · intro x y ax1 ax2 h1 h2 hax1 hax2
      simp only [ex01AnonTwoNamedOnNonroot, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl
      · rcases h2 with rfl | rfl | rfl
        · rfl
        · obtain ⟨r, h | h⟩ := hax2 <;> simp at h
        · obtain ⟨r, h | h⟩ := hax2 <;> simp at h
      · obtain ⟨r, h | h⟩ := hax1 <;> simp at h
      · obtain ⟨r, h | h⟩ := hax1 <;> simp at h
    · intro z ⟨ax, hax, hocc⟩
      refine ⟨("doc", "x"), ?_, ?_⟩
      · simp only [ex01AnonTwoNamedOnNonroot, List.mem_cons, List.not_mem_nil, or_false] at hax
        rcases hax with rfl | rfl | rfl
        · rcases hocc with h | h
          · injection h with h1 h2
            have hz : z = ("doc", "x") := by cases z; simp_all
            rw [hz]; exact .refl _
          · injection h with h1 h2
            have hz : z = ("doc", "y") := by cases z; simp_all
            rw [hz]
            exact .step (.refl _) ⟨.named (eOrg "p"), Or.inr (List.mem_cons_self ..)⟩
        · rcases hocc with h | h
          · injection h with h1 h2
            have hz : z = ("doc", "y") := by cases z; simp_all
            rw [hz]
            exact .step (.refl _) ⟨.named (eOrg "p"), Or.inr (List.mem_cons_self ..)⟩
          · cases h
        · rcases hocc with h | h
          · injection h with h1 h2
            have hz : z = ("doc", "y") := by cases z; simp_all
            rw [hz]
            exact .step (.refl _) ⟨.named (eOrg "p"), Or.inr (List.mem_cons_self ..)⟩
          · cases h
      · intro ax1 _ h1 _ hlink
        simp only [ex01AnonTwoNamedOnNonroot, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl <;>
        (obtain ⟨r, a, h | h⟩ := hlink <;> simp at h)

/-- Example 02 (`02_haskey_inverse.ofn`): `HasKey(:A (ObjectInverseOf(:p)) ())`.
Valid under W3C §9.5 (`OWL2DLRegular`), though `checkStrictOWL2DL` refuses it. -/
def ex02HasKeyInverse : Ontology :=
  [ .hasKey (.named (eOrg "A")) [.inverse (eOrg "p")] [] ]

/-- `ex02HasKeyInverse` satisfies `OWL2DLRegular datatypeMap`. -/
theorem ex02HasKeyInverse_OWL2DLRegular :
    OWL2DLRegular datatypeMap ex02HasKeyInverse := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ax hax
    simp only [ex02HasKeyInverse, List.mem_singleton] at hax; subst hax
    refine ⟨validClassIRI_eOrg "A", Or.inl (by decide), ?_, fun _ h => nomatch h⟩
    intro r hr
    simp only [List.mem_singleton] at hr; subst hr
    exact validObjPropIRI_eOrg "p"
  · intro ax hax
    simp only [ex02HasKeyInverse, List.mem_singleton] at hax; subst hax
    exact ⟨trivial, fun _ h => nomatch h⟩
  · refine ⟨?_, fun _ _ => False, fun _ h => h, fun _ _ _ h _ => h, ?_⟩
    · intro dt ⟨ax, hax, hocc⟩
      simp only [ex02HasKeyInverse, List.mem_singleton] at hax; subst hax
      exact nomatch hocc
    · intro dt dr hmem; simp [ex02HasKeyInverse] at hmem
  · intro ax hax
    simp only [ex02HasKeyInverse, List.mem_singleton] at hax; subst hax
    trivial
  · refine ⟨fun _ _ => False, fun _ h => h, fun _ _ _ h _ => h, fun _ _ => Iff.rfl,
      fun _ _ h => h.elim, fun _ _ _ _ h => h, fun _ _ _ h _ => h, ?_⟩
    intro rs s hm; simp [ex02HasKeyInverse] at hm
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro ax hax
      simp only [ex02HasKeyInverse, List.mem_singleton] at hax; subst hax
      trivial
    · intro x prev hw
      cases hw with
      | single he => obtain ⟨r, h | h⟩ := he <;> simp [ex02HasKeyInverse] at h
      | step _ he _ => obtain ⟨r, h | h⟩ := he <;> simp [ex02HasKeyInverse] at h
    · intro x y ax1 _ h1 _ hax1
      obtain ⟨r, h | h⟩ := hax1 <;> (subst h; simp [ex02HasKeyInverse] at h1)
    · intro x ⟨ax, hax, hocc⟩
      simp only [ex02HasKeyInverse, List.mem_singleton] at hax; subst hax
      exact nomatch hocc

/-- Example 04 (`04_duplicate_anon_edge.ofn`): the same anonymous-to-anonymous
`ObjectPropertyAssertion` written twice in the axiom list. Valid under W3C OWL 2 DL
(which treats an ontology as a set of axioms), though `checkStrictOWL2DL` refuses it. -/
def ex04DuplicateAnonEdge : Ontology :=
  [ .objectAssertion (.named (eOrg "p")) (.anonymous "doc" "x") (.anonymous "doc" "y"),
    .objectAssertion (.named (eOrg "p")) (.anonymous "doc" "x") (.anonymous "doc" "y") ]

private theorem ex04_anonEdge_cases {u v : AnonId}
    (he : AnonEdge ex04DuplicateAnonEdge u v) :
    (u = ("doc", "x") ∧ v = ("doc", "y")) ∨ (u = ("doc", "y") ∧ v = ("doc", "x")) := by
  obtain ⟨r, hm | hm⟩ := he <;>
  (simp only [ex04DuplicateAnonEdge, List.mem_cons, List.not_mem_nil, or_false] at hm;
   rcases hm with h | h)
  · injection h with _ h1 h2; injection h1 with hx1 hx2; injection h2 with hy1 hy2
    exact Or.inl ⟨by cases u; simp_all, by cases v; simp_all⟩
  · injection h with _ h1 h2; injection h1 with hx1 hx2; injection h2 with hy1 hy2
    exact Or.inl ⟨by cases u; simp_all, by cases v; simp_all⟩
  · injection h with _ h1 h2; injection h1 with hx1 hx2; injection h2 with hy1 hy2
    exact Or.inr ⟨by cases u; simp_all, by cases v; simp_all⟩
  · injection h with _ h1 h2; injection h1 with hx1 hx2; injection h2 with hy1 hy2
    exact Or.inr ⟨by cases u; simp_all, by cases v; simp_all⟩

private theorem ex04_anonWalk_ne {s prev cur : AnonId}
    (hw : AnonWalk ex04DuplicateAnonEdge s prev cur) :
    (prev = ("doc", "x") ∧ cur = ("doc", "y") ∧ s = ("doc", "x")) ∨
    (prev = ("doc", "y") ∧ cur = ("doc", "x") ∧ s = ("doc", "y")) := by
  induction hw with
  | single he =>
    rcases ex04_anonEdge_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩
  | step _ he hne ih =>
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases ex04_anonEdge_cases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp at h1
    · exact (hne h2).elim
    · exact (hne h2).elim
    · simp at h1

/-- `ex04DuplicateAnonEdge` satisfies `OWL2DLRegular datatypeMap`. -/
theorem ex04DuplicateAnonEdge_OWL2DLRegular :
    OWL2DLRegular datatypeMap ex04DuplicateAnonEdge := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ax hax
    simp only [ex04DuplicateAnonEdge, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl <;>
      exact ⟨validObjPropIRI_eOrg "p", ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · intro ax hax
    simp only [ex04DuplicateAnonEdge, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl <;> trivial
  · refine ⟨?_, fun _ _ => False, fun _ h => h, fun _ _ _ h _ => h, ?_⟩
    · intro dt ⟨ax, hax, hocc⟩
      simp only [ex04DuplicateAnonEdge, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl <;> exact nomatch hocc
    · intro dt dr hmem; simp [ex04DuplicateAnonEdge] at hmem
  · intro ax hax
    simp only [ex04DuplicateAnonEdge, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl <;> trivial
  · refine ⟨fun _ _ => False, fun _ h => h, fun _ _ _ h _ => h, fun _ _ => Iff.rfl,
      fun _ _ h => h.elim, fun _ _ _ _ h => h, fun _ _ _ h _ => h, ?_⟩
    intro rs s hm; simp [ex04DuplicateAnonEdge] at hm
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro ax hax
      simp only [ex04DuplicateAnonEdge, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl <;> trivial
    · intro x prev hw
      rcases ex04_anonWalk_ne hw with ⟨_, hx1, hx2⟩ | ⟨_, hx1, hx2⟩ <;>
      (rw [hx1] at hx2; simp at hx2)
    · intro x y ax1 ax2 h1 h2 _ _
      simp only [ex04DuplicateAnonEdge, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rfl
    · intro z _
      refine ⟨z, .refl z, fun ax1 _ h1 _ hlink => ?_⟩
      simp only [ex04DuplicateAnonEdge, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> (obtain ⟨r, a, h | h⟩ := hlink <;> simp at h)

end Sabrina.OWL2.SpecDL
