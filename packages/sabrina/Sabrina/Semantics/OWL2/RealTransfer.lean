import Sabrina.Semantics.OWL2.DirectSemantics
import Sabrina.Semantics.Data.Datatypes.RealDatatype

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

/-! ## 2. Counting through an injection -/

private theorem exists_preimage_list {α β : Type} (f : α → β) :
    ∀ xs : List β, (∀ b ∈ xs, ∃ a, f a = b) → ∃ ys : List α, ys.map f = xs
  | [], _ => ⟨[], rfl⟩
  | b :: bs, h => by
    obtain ⟨a, ha⟩ := h b (List.mem_cons_self ..)
    obtain ⟨ys, hys⟩ := exists_preimage_list f bs (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    exact ⟨a :: ys, by simp [ha, hys]⟩

/-- `AtLeast` is unchanged by an injection whose image contains every witness. -/
theorem atLeast_map_iff {α β : Type} (f : α → β) (hinj : ∀ {a b}, f a = f b → a = b)
    (p : β → Prop) (hsurj : ∀ b, p b → ∃ a, f a = b) (n : Nat) :
    AtLeast n p ↔ AtLeast n (fun a => p (f a)) := by
  constructor
  · rintro ⟨xs, hl, hnd, hp⟩
    obtain ⟨ys, rfl⟩ := exists_preimage_list f xs (fun b hb => hsurj b (hp b hb))
    refine ⟨ys, by simpa using hl, ?_, fun a ha => hp _ (List.mem_map_of_mem ha)⟩
    have hpw := List.pairwise_map.mp hnd
    exact hpw.imp fun hne heq => hne (congrArg f heq)
  · rintro ⟨ys, hl, hnd, hp⟩
    refine ⟨ys.map f, by simpa using hl, ?_, ?_⟩
    · exact List.pairwise_map.mpr (hnd.imp fun hne heq => hne (hinj heq))
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact hp a ha

private theorem atLeast_congr {α : Type} {p q : α → Prop} (h : ∀ a, p a ↔ q a) (n : Nat) :
    AtLeast n p ↔ AtLeast n q := by
  have : p = q := funext fun a => propext (h a)
  subst this; exact Iff.rfl

private theorem pairwise_congr {α : Type} {l : List α} {R S : α → α → Prop}
    (h : ∀ a ∈ l, ∀ b ∈ l, R a b ↔ S a b) : l.Pairwise R ↔ l.Pairwise S :=
  ⟨fun hp => hp.imp_of_mem fun ha hb hr => (h _ ha _ hb).mp hr,
   fun hp => hp.imp_of_mem fun ha hb hr => (h _ ha _ hb).mpr hr⟩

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

/-! Helpers. -/

private theorem realFree_data {r : IRI} {t : DataRange}
    (h : (r != topDataProperty && t.realFree) = true) : r ≠ topDataProperty ∧ t.realFree = true := by
  simpa only [Bool.and_eq_true, bne_iff_ne, ne_eq] using h

private theorem all_mem {α : Type} {p : α → Bool} {l : List α} (h : l.all p = true) {a : α}
    (ha : a ∈ l) : p a = true := List.all_eq_true.mp h a ha

private theorem ne_top_of_all {l : List IRI} (h : l.all (· != topDataProperty) = true) {r : IRI}
    (hr : r ∈ l) : r ≠ topDataProperty := by
  have := all_mem h hr; simpa only [bne_iff_ne, ne_eq] using this

namespace DataSim

variable {d₁ d₂ : DatatypeMap} {i : Interpretation d₁} {j : Interpretation d₂} (S : DataSim i j)
include S

theorem fo_inj {x y : i.Object} (h : S.fo x = S.fo y) : x = y := by
  have := congrArg S.go h
  rwa [S.go_fo, S.go_fo] at this

theorem fo_eq_iff {x y : i.Object} : S.fo x = S.fo y ↔ x = y :=
  ⟨S.fo_inj, fun h => h ▸ rfl⟩

theorem fd_eq_iff {y z : i.Data} : S.fd y = S.fd z ↔ y = z :=
  ⟨S.fd_inj, fun h => h ▸ rfl⟩

theorem forall_obj (P : j.Object → Prop) : (∀ y, P y) ↔ ∀ x, P (S.fo x) :=
  ⟨fun h _ => h _, fun h y => S.fo_go y ▸ h (S.go y)⟩

theorem exists_obj (P : j.Object → Prop) : (∃ y, P y) ↔ ∃ x, P (S.fo x) :=
  ⟨fun ⟨y, hy⟩ => ⟨S.go y, (S.fo_go y).symm ▸ hy⟩, fun ⟨_, hx⟩ => ⟨_, hx⟩⟩

theorem objectHolds_iff (r : ObjectProperty) (x y : i.Object) :
    objectHolds j r (S.fo x) (S.fo y) ↔ objectHolds i r x y := by
  cases r <;> exact S.objs ..

theorem dp_fd {r : IRI} (hr : r ≠ topDataProperty) (x : i.Object) (y : i.Data) :
    j.dataProperties r (S.fo x) (S.fd y) ↔ i.dataProperties r x y := by
  rw [S.dprops r hr]
  exact ⟨fun ⟨y', he, h⟩ => S.fd_inj he ▸ h, fun h => ⟨y, rfl, h⟩⟩

theorem forall_data {r : IRI} (hr : r ≠ topDataProperty) (x : i.Object) (Q : j.Data → Prop) :
    (∀ z, j.dataProperties r (S.fo x) z → Q z) ↔ ∀ y, i.dataProperties r x y → Q (S.fd y) := by
  constructor
  · intro h y hy; exact h _ ((S.dp_fd hr x y).mpr hy)
  · intro h z hz
    obtain ⟨y, rfl, hy⟩ := (S.dprops r hr x z).mp hz
    exact h y hy

theorem exists_data {r : IRI} (hr : r ≠ topDataProperty) (x : i.Object) (Q : j.Data → Prop) :
    (∃ z, j.dataProperties r (S.fo x) z ∧ Q z) ↔ ∃ y, i.dataProperties r x y ∧ Q (S.fd y) := by
  constructor
  · rintro ⟨z, hz, hq⟩
    obtain ⟨y, rfl, hy⟩ := (S.dprops r hr x z).mp hz
    exact ⟨y, hy, hq⟩
  · rintro ⟨y, hy, hq⟩; exact ⟨_, (S.dp_fd hr x y).mpr hy, hq⟩

theorem dataHolds_iff : ∀ (t : DataRange), t.realFree = true → ∀ y,
    dataHolds j (S.fd y) t ↔ dataHolds i y t
  | .datatype r, h, y => by
    simp only [DataRange.realFree, bne_iff_ne, ne_eq] at h
    exact S.dtypes r h y
  | .complement r, h, y => by
    simp only [DataRange.realFree] at h
    exact not_congr (dataHolds_iff r h y)
  | .intersection a b, h, y => by
    simp only [DataRange.realFree, Bool.and_eq_true] at h
    exact and_congr (dataHolds_iff a h.1 y) (dataHolds_iff b h.2 y)
  | .union a b, h, y => by
    simp only [DataRange.realFree, Bool.and_eq_true] at h
    exact or_congr (dataHolds_iff a h.1 y) (dataHolds_iff b h.2 y)
  | .oneOf ls, _, y => by
    simp only [dataHolds, S.lit, S.fd_eq_iff]
  | .restriction t fs, h, y => by
    simp only [DataRange.realFree, bne_iff_ne, ne_eq] at h
    exact and_congr (S.dtypes t h y) (forall_congr' fun f => imp_congr_right fun _ => S.facets t f h y)

theorem dataCount_iff {r : IRI} (hr : r ≠ topDataProperty) {t : DataRange} (ht : t.realFree = true)
    (x : i.Object) (n : Nat) :
    AtLeast n (fun z => j.dataProperties r (S.fo x) z ∧ dataHolds j z t) ↔
      AtLeast n (fun y => i.dataProperties r x y ∧ dataHolds i y t) := by
  rw [atLeast_map_iff S.fd S.fd_inj _ (fun z hz => by
    obtain ⟨y, hy, _⟩ := (S.dprops r hr x z).mp hz.1; exact ⟨y, hy⟩)]
  exact atLeast_congr (fun y => and_congr (S.dp_fd hr x y) (S.dataHolds_iff t ht y)) n

theorem objCount_iff (r : ObjectProperty) {c : ClassExpr} {x : i.Object}
    (hc : ∀ y, classHolds j (S.fo y) c ↔ classHolds i y c) (n : Nat) :
    AtLeast n (fun y => objectHolds j r (S.fo x) y ∧ classHolds j y c) ↔
      AtLeast n (fun y => objectHolds i r x y ∧ classHolds i y c) := by
  rw [atLeast_map_iff S.fo S.fo_inj _ (fun y _ => ⟨S.go y, S.fo_go y⟩)]
  exact atLeast_congr (fun y => and_congr (S.objectHolds_iff r x y) (hc y)) n

theorem classHolds_iff : ∀ (c : ClassExpr), c.realFree = true → ∀ x,
    classHolds j (S.fo x) c ↔ classHolds i x c
  | .named a, _, x => S.classes a x
  | .complement c, h, x => not_congr (classHolds_iff c h x)
  | .intersection a b, h, x => by
    simp only [ClassExpr.realFree, Bool.and_eq_true] at h
    exact and_congr (classHolds_iff a h.1 x) (classHolds_iff b h.2 x)
  | .union a b, h, x => by
    simp only [ClassExpr.realFree, Bool.and_eq_true] at h
    exact or_congr (classHolds_iff a h.1 x) (classHolds_iff b h.2 x)
  | .oneOf inds, _, x => by
    simp only [classHolds, S.inds, S.fo_eq_iff]
  | .objectSome r c, h, x => by
    simp only [classHolds]
    rw [S.exists_obj]
    exact exists_congr fun y => and_congr (S.objectHolds_iff r x y) (classHolds_iff c h y)
  | .objectAll r c, h, x => by
    simp only [classHolds]
    rw [S.forall_obj]
    exact forall_congr' fun y => imp_congr (S.objectHolds_iff r x y) (classHolds_iff c h y)
  | .objectValue r a, _, x => by
    simp only [classHolds, S.inds]; exact S.objectHolds_iff r x _
  | .objectSelf r, _, x => S.objectHolds_iff r x x
  | .objectMin n r c, h, x => S.objCount_iff r (classHolds_iff c h) n
  | .objectMax n r c, h, x => not_congr (S.objCount_iff r (classHolds_iff c h) (n+1))
  | .objectExact n r c, h, x =>
    and_congr (S.objCount_iff r (classHolds_iff c h) n)
      (not_congr (S.objCount_iff r (classHolds_iff c h) (n+1)))
  | .dataSome r t, h, x => by
    obtain ⟨hr, ht⟩ := realFree_data h
    simp only [classHolds]
    rw [S.exists_data hr]
    exact exists_congr fun y => and_congr_right fun _ => S.dataHolds_iff t ht y
  | .dataAll r t, h, x => by
    obtain ⟨hr, ht⟩ := realFree_data h
    simp only [classHolds]
    rw [S.forall_data hr]
    exact forall_congr' fun y => imp_congr_right fun _ => S.dataHolds_iff t ht y
  | .dataValue r l, h, x => by
    simp only [ClassExpr.realFree, bne_iff_ne, ne_eq] at h
    simp only [classHolds, S.lit]; exact S.dp_fd h x _
  | .dataMin n r t, h, x => by
    obtain ⟨hr, ht⟩ := realFree_data h
    exact S.dataCount_iff hr ht x n
  | .dataMax n r t, h, x => by
    obtain ⟨hr, ht⟩ := realFree_data h
    exact not_congr (S.dataCount_iff hr ht x (n+1))
  | .dataExact n r t, h, x => by
    obtain ⟨hr, ht⟩ := realFree_data h
    exact and_congr (S.dataCount_iff hr ht x n) (not_congr (S.dataCount_iff hr ht x (n+1)))

theorem rolePath_iff : ∀ (rs : List ObjectProperty) (x y : i.Object),
    rolePath j rs (S.fo x) (S.fo y) ↔ rolePath i rs x y
  | [], x, y => S.fo_eq_iff
  | r :: rs, x, y => by
    simp only [rolePath]
    rw [S.exists_obj]
    exact exists_congr fun z => and_congr (S.objectHolds_iff r x z) (rolePath_iff rs z y)

theorem axiomHolds_iff (a : Axiom) (h : a.realFree = true) : axiomHolds j a ↔ axiomHolds i a := by
  cases a with
  | subClassOf a b =>
    simp only [Axiom.realFree, Bool.and_eq_true] at h
    simp only [axiomHolds]; rw [S.forall_obj]
    exact forall_congr' fun x => imp_congr (S.classHolds_iff a h.1 x) (S.classHolds_iff b h.2 x)
  | equivalentClasses cs =>
    simp only [Axiom.realFree] at h
    simp only [axiomHolds]
    refine forall_congr' fun a => forall_congr' fun ha => forall_congr' fun b => forall_congr' fun hb => ?_
    rw [S.forall_obj]
    exact forall_congr' fun x =>
      iff_congr (S.classHolds_iff a (all_mem h ha) x) (S.classHolds_iff b (all_mem h hb) x)
  | disjointClasses cs =>
    simp only [Axiom.realFree] at h
    simp only [axiomHolds]
    refine pairwise_congr fun a ha b hb => ?_
    rw [S.forall_obj]
    exact forall_congr' fun x =>
      not_congr (and_congr (S.classHolds_iff a (all_mem h ha) x) (S.classHolds_iff b (all_mem h hb) x))
  | disjointUnion hd cs =>
    simp only [Axiom.realFree] at h
    simp only [axiomHolds]
    refine and_congr ?_ (pairwise_congr fun a ha b hb => ?_)
    · rw [S.forall_obj]
      exact forall_congr' fun x => iff_congr (S.classes hd x)
        (exists_congr fun c => and_congr_right fun hc => S.classHolds_iff c (all_mem h hc) x)
    · rw [S.forall_obj]
      exact forall_congr' fun x =>
        not_congr (and_congr (S.classHolds_iff a (all_mem h ha) x) (S.classHolds_iff b (all_mem h hb) x))
  | subObjectProperty r s =>
    simp only [axiomHolds]; rw [S.forall_obj]
    refine forall_congr' fun x => ?_; rw [S.forall_obj]
    exact forall_congr' fun y => imp_congr (S.objectHolds_iff r x y) (S.objectHolds_iff s x y)
  | subObjectPropertyChain rs s =>
    simp only [axiomHolds]; rw [S.forall_obj]
    refine forall_congr' fun x => ?_; rw [S.forall_obj]
    exact forall_congr' fun y => imp_congr (S.rolePath_iff rs x y) (S.objectHolds_iff s x y)
  | equivalentObjectProperties rs =>
    simp only [axiomHolds]
    refine forall_congr' fun r => forall_congr' fun _ => forall_congr' fun s => forall_congr' fun _ => ?_
    rw [S.forall_obj]; refine forall_congr' fun x => ?_; rw [S.forall_obj]
    exact forall_congr' fun y => iff_congr (S.objectHolds_iff r x y) (S.objectHolds_iff s x y)
  | disjointObjectProperties rs =>
    simp only [axiomHolds]
    refine pairwise_congr fun r _ s _ => ?_
    rw [S.forall_obj]; refine forall_congr' fun x => ?_; rw [S.forall_obj]
    exact forall_congr' fun y => not_congr (and_congr (S.objectHolds_iff r x y) (S.objectHolds_iff s x y))
  | inverseObjectProperties r s =>
    simp only [axiomHolds]; rw [S.forall_obj]
    refine forall_congr' fun x => ?_; rw [S.forall_obj]
    exact forall_congr' fun y => iff_congr (S.objectHolds_iff r x y) (S.objectHolds_iff s y x)
  | objectPropertyDomain r c =>
    simp only [Axiom.realFree] at h
    simp only [axiomHolds]; rw [S.forall_obj]
    refine forall_congr' fun x => ?_; rw [S.forall_obj]
    exact forall_congr' fun y => imp_congr (S.objectHolds_iff r x y) (S.classHolds_iff c h x)
  | objectPropertyRange r c =>
    simp only [Axiom.realFree] at h
    simp only [axiomHolds]; rw [S.forall_obj]
    refine forall_congr' fun x => ?_; rw [S.forall_obj]
    exact forall_congr' fun y => imp_congr (S.objectHolds_iff r x y) (S.classHolds_iff c h y)
  | functionalObjectProperty r =>
    simp only [axiomHolds]; rw [S.forall_obj]
    refine forall_congr' fun x => ?_; rw [S.forall_obj]
    refine forall_congr' fun y => ?_; rw [S.forall_obj]
    exact forall_congr' fun z =>
      imp_congr (S.objectHolds_iff r x y) (imp_congr (S.objectHolds_iff r x z) S.fo_eq_iff)
  | inverseFunctionalObjectProperty r =>
    simp only [axiomHolds]; rw [S.forall_obj]
    refine forall_congr' fun x => ?_; rw [S.forall_obj]
    refine forall_congr' fun y => ?_; rw [S.forall_obj]
    exact forall_congr' fun z =>
      imp_congr (S.objectHolds_iff r y x) (imp_congr (S.objectHolds_iff r z x) S.fo_eq_iff)
  | reflexiveObjectProperty r =>
    simp only [axiomHolds]; rw [S.forall_obj]
    exact forall_congr' fun x => S.objectHolds_iff r x x
  | irreflexiveObjectProperty r =>
    simp only [axiomHolds]; rw [S.forall_obj]
    exact forall_congr' fun x => not_congr (S.objectHolds_iff r x x)
  | symmetricObjectProperty r =>
    simp only [axiomHolds]; rw [S.forall_obj]
    refine forall_congr' fun x => ?_; rw [S.forall_obj]
    exact forall_congr' fun y => imp_congr (S.objectHolds_iff r x y) (S.objectHolds_iff r y x)
  | asymmetricObjectProperty r =>
    simp only [axiomHolds]; rw [S.forall_obj]
    refine forall_congr' fun x => ?_; rw [S.forall_obj]
    exact forall_congr' fun y => imp_congr (S.objectHolds_iff r x y) (not_congr (S.objectHolds_iff r y x))
  | transitiveObjectProperty r =>
    simp only [axiomHolds]; rw [S.forall_obj]
    refine forall_congr' fun x => ?_; rw [S.forall_obj]
    refine forall_congr' fun y => ?_; rw [S.forall_obj]
    exact forall_congr' fun z => imp_congr (S.objectHolds_iff r x y)
      (imp_congr (S.objectHolds_iff r y z) (S.objectHolds_iff r x z))
  | subDataProperty r s =>
    simp only [Axiom.realFree, bne_iff_ne, ne_eq] at h
    simp only [axiomHolds]
    by_cases hs : s = topDataProperty
    · -- `SubDataPropertyOf(r, owl:topDataProperty)` holds in every interpretation.
      subst hs
      exact ⟨fun _ _ _ _ => i.topDataExt _ _, fun _ _ _ _ => j.topDataExt _ _⟩
    rw [S.forall_obj]
    refine forall_congr' fun x => ?_
    rw [S.forall_data h x]
    exact forall_congr' fun y => imp_congr_right fun _ => S.dp_fd hs x y
  | equivalentDataProperties rs =>
    simp only [Axiom.realFree] at h
    simp only [axiomHolds]
    refine forall_congr' fun r => forall_congr' fun hr => forall_congr' fun s => forall_congr' fun hs => ?_
    have hr' := ne_top_of_all h hr
    have hs' := ne_top_of_all h hs
    rw [S.forall_obj]; refine forall_congr' fun x => ?_
    constructor
    · intro hz y; rw [← S.dp_fd hr' x y, ← S.dp_fd hs' x y]; exact hz _
    · intro hy z
      rw [S.dprops r hr' x z, S.dprops s hs' x z]
      exact exists_congr fun y => and_congr_right fun _ => hy y
  | disjointDataProperties rs =>
    simp only [Axiom.realFree] at h
    simp only [axiomHolds]
    refine pairwise_congr fun r hr s hs => ?_
    have hr' := ne_top_of_all h hr
    have hs' := ne_top_of_all h hs
    rw [S.forall_obj]; refine forall_congr' fun x => ?_
    constructor
    · rintro hz y ⟨h1, h2⟩; exact hz _ ⟨(S.dp_fd hr' x y).mpr h1, (S.dp_fd hs' x y).mpr h2⟩
    · rintro hy z ⟨h1, h2⟩
      obtain ⟨y, rfl, h1'⟩ := (S.dprops r hr' x z).mp h1
      exact hy y ⟨h1', (S.dp_fd hs' x y).mp h2⟩
  | dataPropertyDomain r c =>
    simp only [Axiom.realFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [axiomHolds]; rw [S.forall_obj]
    refine forall_congr' fun x => ?_
    rw [S.forall_data h.1 x]
    exact forall_congr' fun _ => imp_congr_right fun _ => S.classHolds_iff c h.2 x
  | dataPropertyRange r t =>
    simp only [Axiom.realFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [axiomHolds]; rw [S.forall_obj]
    refine forall_congr' fun x => ?_
    rw [S.forall_data h.1 x]
    exact forall_congr' fun y => imp_congr_right fun _ => S.dataHolds_iff t h.2 y
  | functionalDataProperty r =>
    simp only [Axiom.realFree, bne_iff_ne, ne_eq] at h
    simp only [axiomHolds]; rw [S.forall_obj]
    refine forall_congr' fun x => ?_
    constructor
    · intro hj y z hy hz
      exact S.fd_inj (hj _ _ ((S.dp_fd h x y).mpr hy) ((S.dp_fd h x z).mpr hz))
    · intro hi y z hy hz
      obtain ⟨y', rfl, hy'⟩ := (S.dprops r h x y).mp hy
      obtain ⟨z', rfl, hz'⟩ := (S.dprops r h x z).mp hz
      rw [hi y' z' hy' hz']
  | datatypeDefinition _ _ => simp [Axiom.realFree] at h
  | hasKey c rs ds =>
    simp only [Axiom.realFree, Bool.and_eq_true] at h
    simp only [axiomHolds]; rw [S.forall_obj]
    refine forall_congr' fun x => ?_; rw [S.forall_obj]
    refine forall_congr' fun y => ?_
    refine imp_congr (S.classHolds_iff c h.1 x) (imp_congr (S.classHolds_iff c h.1 y)
      (imp_congr (S.named x) (imp_congr (S.named y) (imp_congr ?_ (imp_congr ?_ S.fo_eq_iff)))))
    · refine forall_congr' fun r => imp_congr_right fun _ => ?_
      rw [S.exists_obj]
      exact exists_congr fun z => and_congr (S.named z)
        (and_congr (S.objectHolds_iff r x z) (S.objectHolds_iff r y z))
    · refine forall_congr' fun r => forall_congr' fun hr => ?_
      have hr' := ne_top_of_all h.2 hr
      rw [S.exists_data hr' x]
      exact exists_congr fun w => and_congr_right fun _ => S.dp_fd hr' y w
  | sameIndividuals as =>
    simp only [axiomHolds, S.inds, S.fo_eq_iff]
  | differentIndividuals as =>
    simp only [axiomHolds, S.inds, ne_eq, S.fo_eq_iff]
  | classAssertion c a =>
    simp only [Axiom.realFree] at h
    simp only [axiomHolds, S.inds]; exact S.classHolds_iff c h _
  | objectAssertion r a b =>
    simp only [axiomHolds, S.inds]; exact S.objectHolds_iff r _ _
  | negativeObjectAssertion r a b =>
    simp only [axiomHolds, S.inds]; exact not_congr (S.objectHolds_iff r _ _)
  | dataAssertion r a l =>
    simp only [Axiom.realFree, bne_iff_ne, ne_eq] at h
    simp only [axiomHolds, S.inds, S.lit]; exact S.dp_fd h _ _
  | negativeDataAssertion r a l =>
    simp only [Axiom.realFree, bne_iff_ne, ne_eq] at h
    simp only [axiomHolds, S.inds, S.lit]; exact not_congr (S.dp_fd h _ _)

theorem satisfies_iff {o : Ontology} (ho : o.realFree = true) : satisfies j o ↔ satisfies i o :=
  forall_congr' fun a => forall_congr' fun ha =>
    S.axiomHolds_iff a (List.all_eq_true.mp ho a ha)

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

theorem models_iff {o : Ontology} (ho : o.realFree = true) : models j o ↔ models i o := by
  constructor
  · rintro ⟨assignJ, h⟩
    let assign : String → String → i.Object := fun d k => S.go (assignJ d k)
    have hfun : (fun d k => S.fo (assign d k)) = assignJ := by
      funext d k; exact S.fo_go _
    have S' := S.withAnonymous assign
    rw [hfun] at S'
    exact ⟨assign, (S'.satisfies_iff ho).mp h⟩
  · rintro ⟨assign, h⟩
    exact ⟨_, ((S.withAnonymous assign).satisfies_iff ho).mpr h⟩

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

/-! ### From a `datatypeMap` model to a `realDatatypeMap` model -/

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

/-! ### From a `realDatatypeMap` model to a `datatypeMap` model -/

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

private theorem ofRealEmbed_of_proper {v : Value} (h : v.proper) :
    ofRealEmbed j v = .inl (j.embedValue (.inl v)) := by
  simp [ofRealEmbed, h]

private theorem proper_of_ofRealEmbed {v : Value} {y : j.Data} (h : ofRealEmbed j v = .inl y) :
    v.proper := by
  by_cases hp : v.proper
  · exact hp
  · simp [ofRealEmbed, hp] at h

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

theorem Interpretation.ofReal_embedValue_of_proper {v : Value} (h : v.proper) :
    j.ofReal.embedValue v = .inl (j.embedValue (.inl v)) :=
  ofRealEmbed_of_proper j h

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

/-! ## 5. The bridge -/

/-- On real-free ontologies, consistency under `datatypeMap` is consistency under the
    official OWL 2 datatype map. -/
theorem satisfiable_real_iff {o : Ontology} (ho : o.realFree = true) :
    Satisfiable datatypeMap o ↔ Satisfiable realDatatypeMap o :=
  ⟨fun ⟨i, hi⟩ => ⟨i.toReal, (i.toRealSim.models_iff ho).mpr hi⟩,
   fun ⟨j, hj⟩ => ⟨j.ofReal, (j.ofRealSim.models_iff ho).mpr hj⟩⟩

/-- On real-free ontologies and queries, entailment under `datatypeMap` is entailment under
    the official OWL 2 datatype map. -/
theorem entails_real_iff {o q : Ontology} (ho : o.realFree = true) (hq : q.realFree = true) :
    Entails datatypeMap o q ↔ Entails realDatatypeMap o q := by
  constructor
  · intro h j hj
    have hi := (j.ofRealSim.models_iff ho).mpr hj
    exact (j.ofRealSim.models_iff hq).mp (h _ hi)
  · intro h i hi
    have hj := (i.toRealSim.models_iff ho).mpr hi
    exact (i.toRealSim.models_iff hq).mp (h _ hj)

end Sabrina.OWL2
