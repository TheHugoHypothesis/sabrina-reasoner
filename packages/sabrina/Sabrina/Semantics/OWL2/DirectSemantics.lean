import Sabrina.Semantics.OWL2.Syntax

/-! Model theory for the typed axiom closure. The datatype map is a parameter.
Its value space embeds into the data domain, which may contain other values.
The object and data carriers are separate sorts, so they can always be
realized as disjoint sets by tagging them. -/

namespace Sabrina.OWL2

structure DatatypeMap where
  Value : Type
  builtin : IRI → Prop
  valueSpace : IRI → Value → Prop
  lexicalValue : Literal → Option Value
  applicableFacet : IRI → IRI → Value → Prop
  /-- The first IRI names the restricted datatype and the second names the facet. -/
  facetSpace : IRI → IRI → Value → Value → Prop
  literal_not_builtin : ¬ builtin literalDatatype
  lexical_typed : ∀ l v, lexicalValue l = some v → builtin l.datatype ∧ valueSpace l.datatype v
  facet_typed : ∀ t f v w, applicableFacet t f v → facetSpace t f v w → valueSpace t w

def DatatypeMap.validLiteral (d : DatatypeMap) (l : Literal) : Prop :=
  ∃ v, d.lexicalValue l = some v

def DatatypeMap.validFacet (d : DatatypeMap) (t : IRI) (f : Facet) : Prop :=
  d.builtin t ∧ ∃ v, d.lexicalValue f.bound = some v ∧ d.applicableFacet t f.name v

structure Interpretation (d : DatatypeMap) where
  Object : Type
  objectNonempty : Nonempty Object
  Data : Type
  dataNonempty : Nonempty Data
  embedValue : d.Value → Data
  embedValue_injective : ∀ {v w}, embedValue v = embedValue w → v = w
  classes : IRI → Object → Prop
  objectProperties : IRI → Object → Object → Prop
  dataProperties : IRI → Object → Data → Prop
  individuals : Individual → Object
  datatypes : IRI → Data → Prop
  literalValue : Literal → Data
  lexicalAgreement : ∀ l v, d.lexicalValue l = some v → literalValue l = embedValue v
  named : Object → Prop
  namedIndividual : ∀ a, named (individuals (.named a))
  thingExt : ∀ x, classes thing x
  nothingExt : ∀ x, ¬ classes nothing x
  topObjectExt : ∀ x y, objectProperties topObjectProperty x y
  bottomObjectExt : ∀ x y, ¬ objectProperties bottomObjectProperty x y
  topDataExt : ∀ x y, dataProperties topDataProperty x y
  bottomDataExt : ∀ x y, ¬ dataProperties bottomDataProperty x y
  literalDatatypeExt : ∀ y, datatypes literalDatatype y
  datatypeAgreement : ∀ r, d.builtin r → ∀ y,
    datatypes r y ↔ ∃ v, d.valueSpace r v ∧ embedValue v = y

variable {d : DatatypeMap}

def objectHolds (i : Interpretation d) (r : ObjectProperty) (x y : i.Object) : Prop :=
  match r with
  | .named r => i.objectProperties r x y
  | .inverse r => i.objectProperties r y x

def facetHolds (i : Interpretation d) (t : IRI) (f : Facet) (x : i.Data) : Prop :=
  ∃ bound value, d.lexicalValue f.bound = some bound ∧ d.facetSpace t f.name bound value ∧
    i.embedValue value = x

def dataHolds (i : Interpretation d) (x : i.Data) : DataRange → Prop
  | .datatype r => i.datatypes r x
  | .complement r => ¬ dataHolds i x r
  | .intersection a b => dataHolds i x a ∧ dataHolds i x b
  | .union a b => dataHolds i x a ∨ dataHolds i x b
  | .oneOf ls => ∃ l ∈ ls, i.literalValue l = x
  | .restriction t fs => i.datatypes t x ∧ ∀ f ∈ fs, facetHolds i t f x

/-- Finite bounds count distinct denotations, even in an infinite domain. -/
def AtLeast {α : Type} (n : Nat) (p : α → Prop) : Prop :=
  ∃ xs : List α, xs.length = n ∧ xs.Nodup ∧ ∀ x ∈ xs, p x

def Exactly {α : Type} (n : Nat) (p : α → Prop) : Prop :=
  AtLeast n p ∧ ¬ AtLeast (n+1) p

def classHolds (i : Interpretation d) (x : i.Object) : ClassExpr → Prop
  | .named c => i.classes c x
  | .complement c => ¬ classHolds i x c
  | .intersection a b => classHolds i x a ∧ classHolds i x b
  | .union a b => classHolds i x a ∨ classHolds i x b
  | .oneOf inds => ∃ a ∈ inds, i.individuals a = x
  | .objectSome r c => ∃ y, objectHolds i r x y ∧ classHolds i y c
  | .objectAll r c => ∀ y, objectHolds i r x y → classHolds i y c
  | .objectValue r a => objectHolds i r x (i.individuals a)
  | .objectSelf r => objectHolds i r x x
  | .objectMin n r c => AtLeast n (fun y => objectHolds i r x y ∧ classHolds i y c)
  | .objectMax n r c => ¬ AtLeast (n+1) (fun y => objectHolds i r x y ∧ classHolds i y c)
  | .objectExact n r c => Exactly n (fun y => objectHolds i r x y ∧ classHolds i y c)
  | .dataSome r t => ∃ y, i.dataProperties r x y ∧ dataHolds i y t
  | .dataAll r t => ∀ y, i.dataProperties r x y → dataHolds i y t
  | .dataValue r l => i.dataProperties r x (i.literalValue l)
  | .dataMin n r t => AtLeast n (fun y => i.dataProperties r x y ∧ dataHolds i y t)
  | .dataMax n r t => ¬ AtLeast (n+1) (fun y => i.dataProperties r x y ∧ dataHolds i y t)
  | .dataExact n r t => Exactly n (fun y => i.dataProperties r x y ∧ dataHolds i y t)

def rolePath (i : Interpretation d) : List ObjectProperty → i.Object → i.Object → Prop
  | [], x, y => x = y
  | r :: rs, x, y => ∃ z, objectHolds i r x z ∧ rolePath i rs z y

def axiomHolds (i : Interpretation d) : Axiom → Prop
  | .subClassOf a b => ∀ x, classHolds i x a → classHolds i x b
  | .equivalentClasses cs =>
    ∀ a ∈ cs, ∀ b ∈ cs, ∀ x, classHolds i x a ↔ classHolds i x b
  | .disjointClasses cs =>
    cs.Pairwise fun a b => ∀ x, ¬ (classHolds i x a ∧ classHolds i x b)
  | .disjointUnion h cs =>
    (∀ x, i.classes h x ↔ ∃ c ∈ cs, classHolds i x c) ∧
      cs.Pairwise (fun a b => ∀ x, ¬ (classHolds i x a ∧ classHolds i x b))
  | .subObjectProperty r s => ∀ x y, objectHolds i r x y → objectHolds i s x y
  | .subObjectPropertyChain rs s => ∀ x y, rolePath i rs x y → objectHolds i s x y
  | .equivalentObjectProperties rs =>
    ∀ r ∈ rs, ∀ s ∈ rs, ∀ x y, objectHolds i r x y ↔ objectHolds i s x y
  | .disjointObjectProperties rs =>
    rs.Pairwise fun r s => ∀ x y, ¬ (objectHolds i r x y ∧ objectHolds i s x y)
  | .inverseObjectProperties r s => ∀ x y, objectHolds i r x y ↔ objectHolds i s y x
  | .objectPropertyDomain r c => ∀ x y, objectHolds i r x y → classHolds i x c
  | .objectPropertyRange r c => ∀ x y, objectHolds i r x y → classHolds i y c
  | .functionalObjectProperty r => ∀ x y z, objectHolds i r x y → objectHolds i r x z → y = z
  | .inverseFunctionalObjectProperty r =>
    ∀ x y z, objectHolds i r y x → objectHolds i r z x → y = z
  | .reflexiveObjectProperty r => ∀ x, objectHolds i r x x
  | .irreflexiveObjectProperty r => ∀ x, ¬ objectHolds i r x x
  | .symmetricObjectProperty r => ∀ x y, objectHolds i r x y → objectHolds i r y x
  | .asymmetricObjectProperty r => ∀ x y, objectHolds i r x y → ¬ objectHolds i r y x
  | .transitiveObjectProperty r =>
    ∀ x y z, objectHolds i r x y → objectHolds i r y z → objectHolds i r x z
  | .subDataProperty r s => ∀ x y, i.dataProperties r x y → i.dataProperties s x y
  | .equivalentDataProperties rs =>
    ∀ r ∈ rs, ∀ s ∈ rs, ∀ x y, i.dataProperties r x y ↔ i.dataProperties s x y
  | .disjointDataProperties rs =>
    rs.Pairwise fun r s => ∀ x y, ¬ (i.dataProperties r x y ∧ i.dataProperties s x y)
  | .dataPropertyDomain r c => ∀ x y, i.dataProperties r x y → classHolds i x c
  | .dataPropertyRange r t => ∀ x y, i.dataProperties r x y → dataHolds i y t
  | .functionalDataProperty r => ∀ x y z, i.dataProperties r x y → i.dataProperties r x z → y = z
  | .datatypeDefinition r t => ∀ y, i.datatypes r y ↔ dataHolds i y t
  | .hasKey c rs ds =>
    ∀ x y, classHolds i x c → classHolds i y c → i.named x → i.named y →
      (∀ r ∈ rs, ∃ z, i.named z ∧ objectHolds i r x z ∧ objectHolds i r y z) →
      (∀ r ∈ ds, ∃ z, i.dataProperties r x z ∧ i.dataProperties r y z) → x = y
  | .sameIndividuals as => ∀ a ∈ as, ∀ b ∈ as, i.individuals a = i.individuals b
  | .differentIndividuals as => as.Pairwise fun a b => i.individuals a ≠ i.individuals b
  | .classAssertion c a => classHolds i (i.individuals a) c
  | .objectAssertion r a b => objectHolds i r (i.individuals a) (i.individuals b)
  | .negativeObjectAssertion r a b => ¬ objectHolds i r (i.individuals a) (i.individuals b)
  | .dataAssertion r a l => i.dataProperties r (i.individuals a) (i.literalValue l)
  | .negativeDataAssertion r a l => ¬ i.dataProperties r (i.individuals a) (i.literalValue l)

def satisfies (i : Interpretation d) (o : Ontology) : Prop :=
  ∀ a ∈ o, axiomHolds i a

/-- Section 2.4 varies only the interpretation of anonymous individuals. -/
def Interpretation.withAnonymous (i : Interpretation d) (assign : String → String → i.Object) :
    Interpretation d :=
  {i with
    individuals := fun
      | .named a => i.individuals (.named a)
      | .anonymous doc key => assign doc key
    namedIndividual := i.namedIndividual}

def models (i : Interpretation d) (o : Ontology) : Prop :=
  ∃ assign : String → String → i.Object, satisfies (i.withAnonymous assign) o

def Satisfiable (d : DatatypeMap) (o : Ontology) : Prop :=
  ∃ i : Interpretation d, models i o

def Entails (d : DatatypeMap) (o q : Ontology) : Prop :=
  ∀ i : Interpretation d, models i o → models i q

end Sabrina.OWL2
