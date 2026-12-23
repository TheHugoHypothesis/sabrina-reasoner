import Sabrina.Semantics.OWL2.DirectSemantics
import Sabrina.Semantics.Data.Datatypes.RealDatatype
import Proofs.Semantics.Data.Datatypes

/-! # From `datatypeMap` to the official semantics `realDatatypeMap`

`realDatatypeMap` is the OWL 2 datatype map: `owl:real` contains every real number, with the
irrationals represented by Dedekind cuts. The engines decide `datatypeMap`, which has no
irrational reals. The two maps agree on every value except those of `owl:real`.

An axiom is *real-free* when it names no `owl:real` atom, uses `owl:topDataProperty` at most as
the superproperty of a data subproperty axiom (which every interpretation satisfies), and is not a
datatype definition. On real-free ontologies the two semantics have the same satisfiable
ontologies and the same entailments (`satisfiable_real_iff`, `entails_real_iff`). The condition
is a linear syntactic check (`Ontology.realFree`) that the runtime runs before it reports an
answer.

The proof turns a model of either map into a model of the other with the same objects, classes,
object properties and individuals. Existing data elements and data property values are kept;
fresh data elements (irrational cuts, or irrational witnesses) are added only to `owl:real` and
are no property's values. A real-free axiom cannot tell the two models apart (`DataSim`). -/

namespace Sabrina.OWL2

open Datatypes

/-! ## 1. The syntactic condition -/

def DataRange.realFree : DataRange → Bool
  | .datatype t => t != owlReal
  | .complement r => r.realFree
  | .intersection a b | .union a b => a.realFree && b.realFree
  | .oneOf _ => true
  | .restriction t _ => t != owlReal

def ClassExpr.realFree : ClassExpr → Bool
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ => true
  | .complement c => c.realFree
  | .intersection a b | .union a b => a.realFree && b.realFree
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c
  | .objectExact _ _ c => c.realFree
  | .dataSome r t | .dataAll r t | .dataMin _ r t | .dataMax _ r t | .dataExact _ r t =>
    r != topDataProperty && t.realFree
  | .dataValue r _ => r != topDataProperty

def Axiom.realFree : Axiom → Bool
  | .subClassOf a b => a.realFree && b.realFree
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.all ClassExpr.realFree
  | .objectPropertyDomain _ c | .objectPropertyRange _ c => c.realFree
  | .subDataProperty r _ => r != topDataProperty
  | .equivalentDataProperties rs | .disjointDataProperties rs => rs.all (· != topDataProperty)
  | .dataPropertyDomain r c => r != topDataProperty && c.realFree
  | .dataPropertyRange r t => r != topDataProperty && t.realFree
  | .functionalDataProperty r => r != topDataProperty
  | .datatypeDefinition _ _ => false
  | .hasKey c _ ds => c.realFree && ds.all (· != topDataProperty)
  | .classAssertion c _ => c.realFree
  | .dataAssertion r _ _ | .negativeDataAssertion r _ _ => r != topDataProperty
  | .subObjectProperty .. | .subObjectPropertyChain .. | .equivalentObjectProperties _
  | .disjointObjectProperties _ | .inverseObjectProperties .. | .functionalObjectProperty _
  | .inverseFunctionalObjectProperty _ | .reflexiveObjectProperty _
  | .irreflexiveObjectProperty _ | .symmetricObjectProperty _ | .asymmetricObjectProperty _
  | .transitiveObjectProperty _ | .sameIndividuals _ | .differentIndividuals _
  | .objectAssertion .. | .negativeObjectAssertion .. => true

/-- The runtime condition under which a `datatypeMap` answer is an answer under
    `realDatatypeMap`. -/
def Ontology.realFree (o : Ontology) : Bool := o.all Axiom.realFree

/-! ## 3. Simulations that a real-free axiom cannot detect -/

/-- `j` has the objects of `i` (through `fo`), the data of `i` (through `fd`) plus fresh
    elements that no property other than `owl:topDataProperty` reaches, and the same
    membership on every atom except `owl:real`. -/
structure DataSim {d₁ d₂ : DatatypeMap} (i : Interpretation d₁) (j : Interpretation d₂) where
  fo : i.Object → j.Object
  go : j.Object → i.Object
  fo_go : ∀ y, fo (go y) = y
  go_fo : ∀ x, go (fo x) = x
  classes : ∀ c x, j.classes c (fo x) ↔ i.classes c x
  objs : ∀ r x y, j.objectProperties r (fo x) (fo y) ↔ i.objectProperties r x y
  inds : ∀ a, j.individuals a = fo (i.individuals a)
  named : ∀ x, j.named (fo x) ↔ i.named x
  fd : i.Data → j.Data
  fd_inj : ∀ {y z}, fd y = fd z → y = z
  dprops : ∀ r, r ≠ topDataProperty → ∀ x z,
    j.dataProperties r (fo x) z ↔ ∃ y, fd y = z ∧ i.dataProperties r x y
  lit : ∀ l, j.literalValue l = fd (i.literalValue l)
  dtypes : ∀ t, t ≠ owlReal → ∀ y, j.datatypes t (fd y) ↔ i.datatypes t y
  facets : ∀ t f, t ≠ owlReal → ∀ y, facetHolds j t f (fd y) ↔ facetHolds i t f y

namespace DataSim

variable {d₁ d₂ : DatatypeMap} {i : Interpretation d₁} {j : Interpretation d₂} (S : DataSim i j)
include S

/-- Reassigning anonymous individuals keeps the simulation. -/
def withAnonymous (assign : String → String → i.Object) :
    DataSim (i.withAnonymous assign) (j.withAnonymous fun d k => S.fo (assign d k)) where
  fo := S.fo
  go := S.go
  fo_go := S.fo_go
  go_fo := S.go_fo
  classes := S.classes
  objs := S.objs
  inds a := by cases a <;> simp [Interpretation.withAnonymous, S.inds]
  named := S.named
  fd := S.fd
  fd_inj := S.fd_inj
  dprops := S.dprops
  lit := S.lit
  dtypes := S.dtypes
  facets := S.facets

end DataSim

/-! ## 4. The two model constructions -/

private theorem rdm_lex (l : Literal) :
    realDatatypeMap.lexicalValue l = (decodeLiteral l).map Sum.inl := rfl

private theorem dm_lex (l : Literal) : datatypeMap.lexicalValue l = decodeLiteral l := rfl

private theorem notWitness_of_valueSpace {t : IRI} {v : Value} (ht : t ≠ owlReal)
    (hv : valueSpace t v) : v.isIrrationalWitness = false := by
  cases v <;> try rfl
  case irrational q => exact absurd ((valueSpace_irrational_iff t q).mp hv).1 ht

private theorem facetSpace_irrational {t f : IRI} {b : Value} {q : Rat}
    (h : facetSpace t f b (.irrational q)) : t = owlReal := by
  cases b <;> simp only [facetSpace] at h
  exact ((valueSpace_irrational_iff t q).mp h.1).1

private theorem notWitness_of_facetSpace {t f : IRI} {b v : Value} (ht : t ≠ owlReal)
    (h : facetSpace t f b v) : v.isIrrationalWitness = false := by
  cases v <;> try rfl
  case irrational q => exact absurd (facetSpace_irrational h) ht

private theorem realFacetSpace_inr {t f : IRI} {b : Value} {c : IrrationalCut}
    (h : realFacetSpace t f (.inl b) (.inr c)) : t = owlReal := by
  cases b <;> simp only [realFacetSpace] at h
  exact h.1

private theorem bottom_ne_top : bottomDataProperty ≠ topDataProperty := by decide

section ToReal

variable (i : Interpretation datatypeMap)

private def toRealEmbed : RealValue → i.Data ⊕ IrrationalCut
  | .inl v => .inl (i.embedValue v)
  | .inr c => .inr c

open Classical in
noncomputable def Interpretation.toReal : Interpretation realDatatypeMap where
  Object := i.Object
  objectNonempty := i.objectNonempty
  Data := i.Data ⊕ IrrationalCut
  dataNonempty := i.dataNonempty.elim fun y => ⟨.inl y⟩
  embedValue := toRealEmbed i
  embedValue_injective := by
    intro v w h
    cases v <;> cases w <;> simp only [toRealEmbed, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl (i.embedValue_injective h)
    · exact congrArg Sum.inr h
  classes := i.classes
  objectProperties := i.objectProperties
  dataProperties r x
    | .inl y => i.dataProperties r x y
    | .inr _ => r = topDataProperty
  individuals := i.individuals
  datatypes r y :=
    if supportedDatatype r = true then ∃ v, realValueSpace r v ∧ toRealEmbed i v = y
    else match y with
      | .inl y => i.datatypes r y
      | .inr _ => r = literalDatatype
  literalValue l := .inl (i.literalValue l)
  lexicalAgreement l v h := by
    rw [rdm_lex] at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [toRealEmbed, i.lexicalAgreement l w hw]
  named := i.named
  namedIndividual := i.namedIndividual
  thingExt := i.thingExt
  nothingExt := i.nothingExt
  topObjectExt := i.topObjectExt
  bottomObjectExt := i.bottomObjectExt
  topDataExt x y := by cases y <;> simp [i.topDataExt]
  bottomDataExt x y := by
    cases y
    · exact i.bottomDataExt x _
    · exact bottom_ne_top
  literalDatatypeExt y := by
    have hnb : ¬ supportedDatatype literalDatatype = true := realDatatypeMap.literal_not_builtin
    cases y <;> simp only [hnb, Bool.false_eq_true, ↓reduceIte]
    · exact i.literalDatatypeExt _
  datatypeAgreement r hr y := by
    have hb : supportedDatatype r = true := hr
    simp only [hb, ↓reduceIte]; rfl

noncomputable def Interpretation.toRealSim : DataSim i i.toReal where
  fo := id
  go := id
  fo_go _ := rfl
  go_fo _ := rfl
  classes _ _ := Iff.rfl
  objs _ _ _ := Iff.rfl
  inds _ := rfl
  named _ := Iff.rfl
  fd := Sum.inl
  fd_inj h := Sum.inl.inj h
  dprops r hr x z := by
    cases z with
    | inl y' =>
      exact ⟨fun h => ⟨y', rfl, h⟩, fun ⟨y, he, h⟩ => (Sum.inl.inj he) ▸ h⟩
    | inr c =>
      constructor
      · intro h; exact absurd h hr
      · rintro ⟨y, he, _⟩; cases he
  lit _ := rfl
  dtypes t ht y := by
    show (if supportedDatatype t = true then _ else _) ↔ _
    by_cases hb : supportedDatatype t = true
    · simp only [hb, ↓reduceIte]
      rw [i.datatypeAgreement t hb y]
      constructor
      · rintro ⟨v, hv, he⟩
        cases v with
        | inl w => exact ⟨w, hv.2, Sum.inl.inj he⟩
        | inr c => exact absurd hv ht
      · rintro ⟨w, hw, he⟩
        exact ⟨.inl w, ⟨notWitness_of_valueSpace ht hw, hw⟩, by simp [toRealEmbed, he]⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
  facets t f ht y := by
    simp only [facetHolds]
    constructor
    · rintro ⟨rb, rv, hb, hfs, he⟩
      rw [rdm_lex] at hb
      obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.mp hb
      cases rv with
      | inl w => exact ⟨b, w, hb', hfs.2, Sum.inl.inj he⟩
      | inr c => exact absurd (realFacetSpace_inr hfs) ht
    · rintro ⟨b, w, hb, hfs, he⟩
      refine ⟨.inl b, .inl w, by rw [rdm_lex, ← dm_lex, hb]; rfl,
        ⟨notWitness_of_facetSpace ht hfs, hfs⟩, ?_⟩
      show Sum.inl (i.embedValue w) = Sum.inl y
      rw [he]

end ToReal

section OfReal

variable (j : Interpretation realDatatypeMap)

/-- A value of some datatype other than an irrational witness. The other values (witnesses,
    and values outside every value space, such as out-of-range floats) get fresh data in
    `Interpretation.ofReal`, so that no built-in sees them there. -/
def Datatypes.Value.proper (v : Value) : Prop :=
  v.isIrrationalWitness = false ∧ ∃ t, valueSpace t v

theorem Datatypes.Value.proper_of_valueSpace {t : IRI} {v : Value} (ht : t ≠ owlReal) (hv : valueSpace t v) :
    v.proper :=
  ⟨notWitness_of_valueSpace ht hv, t, hv⟩

theorem valueSpace_of_facetSpace {t f : IRI} {b v : Value} (h : facetSpace t f b v) :
    valueSpace t v := by
  cases b <;> cases v <;> simp only [facetSpace] at h
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1

open Classical in
private noncomputable def ofRealEmbed (v : Value) : j.Data ⊕ Value :=
  if v.proper then .inl (j.embedValue (.inl v)) else .inr v

theorem ofRealEmbed_of_proper {v : Value} (h : v.proper) :
    ofRealEmbed j v = .inl (j.embedValue (.inl v)) := by
  simp [ofRealEmbed, h]

open Classical in
noncomputable def Interpretation.ofReal : Interpretation datatypeMap where
  Object := j.Object
  objectNonempty := j.objectNonempty
  Data := j.Data ⊕ Value
  dataNonempty := j.dataNonempty.elim fun y => ⟨.inl y⟩
  embedValue := ofRealEmbed j
  embedValue_injective := by
    intro v w h
    by_cases hv : Datatypes.Value.proper v <;> by_cases hw : Datatypes.Value.proper w <;>
      simp only [ofRealEmbed, hv, hw, ↓reduceIte, Sum.inl.injEq, reduceCtorEq] at h
    all_goals first
      | exact Sum.inl.inj (j.embedValue_injective h)
      | exact Sum.inr.inj h
  classes := j.classes
  objectProperties := j.objectProperties
  dataProperties r x
    | .inl y => j.dataProperties r x y
    | .inr _ => r = topDataProperty
  individuals := j.individuals
  datatypes r y :=
    if supportedDatatype r = true then ∃ v, valueSpace r v ∧ ofRealEmbed j v = y
    else match y with
      | .inl y => j.datatypes r y
      | .inr _ => r = literalDatatype
  literalValue l := .inl (j.literalValue l)
  lexicalAgreement l v h := by
    rw [dm_lex] at h
    rw [ofRealEmbed_of_proper j ⟨decodeLiteral_not_witness h, _, (datatypeMap.lexical_typed l v h).2⟩]
    exact congrArg Sum.inl (j.lexicalAgreement l (.inl v) (by rw [rdm_lex, h]; rfl))
  named := j.named
  namedIndividual := j.namedIndividual
  thingExt := j.thingExt
  nothingExt := j.nothingExt
  topObjectExt := j.topObjectExt
  bottomObjectExt := j.bottomObjectExt
  topDataExt x y := by cases y <;> simp [j.topDataExt]
  bottomDataExt x y := by
    cases y
    · exact j.bottomDataExt x _
    · exact bottom_ne_top
  literalDatatypeExt y := by
    have hnb : ¬ supportedDatatype literalDatatype = true := datatypeMap.literal_not_builtin
    cases y <;> simp only [hnb, Bool.false_eq_true, ↓reduceIte]
    · exact j.literalDatatypeExt _
  datatypeAgreement r hr y := by
    have hb : supportedDatatype r = true := hr
    simp only [hb, ↓reduceIte]; rfl

open Classical in
theorem Interpretation.ofReal_embedValue_of_not_proper {v : Value} (h : ¬ v.proper) :
    j.ofReal.embedValue v = .inr v := by
  show ofRealEmbed j v = _
  simp [ofRealEmbed, h]

noncomputable def Interpretation.ofRealSim : DataSim j j.ofReal where
  fo := id
  go := id
  fo_go _ := rfl
  go_fo _ := rfl
  classes _ _ := Iff.rfl
  objs _ _ _ := Iff.rfl
  inds _ := rfl
  named _ := Iff.rfl
  fd := Sum.inl
  fd_inj h := Sum.inl.inj h
  dprops r hr x z := by
    cases z with
    | inl y' =>
      exact ⟨fun h => ⟨y', rfl, h⟩, fun ⟨y, he, h⟩ => (Sum.inl.inj he) ▸ h⟩
    | inr c =>
      constructor
      · intro h; exact absurd h hr
      · rintro ⟨y, he, _⟩; cases he
  lit _ := rfl
  dtypes t ht y := by
    show (if supportedDatatype t = true then _ else _) ↔ _
    by_cases hb : supportedDatatype t = true
    · simp only [hb, ↓reduceIte]
      rw [j.datatypeAgreement t hb y]
      constructor
      · rintro ⟨v, hv, he⟩
        rw [ofRealEmbed_of_proper j (Value.proper_of_valueSpace ht hv)] at he
        exact ⟨.inl v, ⟨notWitness_of_valueSpace ht hv, hv⟩, Sum.inl.inj he⟩
      · rintro ⟨rv, hv, he⟩
        cases rv with
        | inl v =>
          refine ⟨v, hv.2, ?_⟩
          rw [ofRealEmbed_of_proper j ⟨hv.1, t, hv.2⟩, he]
        | inr c => exact absurd hv ht
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
  facets t f ht y := by
    simp only [facetHolds]
    constructor
    · rintro ⟨b, w, hb, hfs, he⟩
      have hnw := notWitness_of_facetSpace ht hfs
      rw [dm_lex] at hb
      refine ⟨.inl b, .inl w, by rw [rdm_lex, hb]; rfl, ⟨hnw, hfs⟩, ?_⟩
      have he' : ofRealEmbed j w = Sum.inl y := he
      rw [ofRealEmbed_of_proper j ⟨hnw, t, valueSpace_of_facetSpace hfs⟩] at he'
      exact Sum.inl.inj he'
    · rintro ⟨rb, rv, hb, hfs, he⟩
      rw [rdm_lex] at hb
      obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.mp hb
      cases rv with
      | inl w =>
        refine ⟨b, w, hb', hfs.2, ?_⟩
        show ofRealEmbed j w = Sum.inl y
        rw [ofRealEmbed_of_proper j ⟨hfs.1, t, valueSpace_of_facetSpace hfs.2⟩, he]
      | inr c => exact absurd (realFacetSpace_inr hfs) ht

end OfReal

end Sabrina.OWL2
