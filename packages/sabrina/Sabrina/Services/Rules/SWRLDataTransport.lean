import Sabrina.Semantics.OWL2.DirectSemantics

/-! Model transport for a finite value reduction. Object interpretations stay
fixed, while data edges are mapped per subject. Injectivity is required only
on values occurring on the subject's ordinary data edges. Datatype and literal
compatibility are checked separately for the observations made by each axiom. -/

namespace Sabrina.OWL2.SWRL.DataTransport

variable {dm : DatatypeMap}

/-- Ordinary properties at the same subject must use the same value map,
    including when their IRIs denote equivalent properties. -/
structure Transport (i : Interpretation dm) where
  value : i.Object → i.Data → i.Data
  injectiveOnEdges : ∀ {p q x a b}, p ≠ topDataProperty → q ≠ topDataProperty →
    i.dataProperties p x a → i.dataProperties q x b → value x a = value x b → a = b

variable {i : Interpretation dm} (t : Transport i)

def Transport.mapValue (p : IRI) (x : i.Object) (y : i.Data) : i.Data :=
  if p = topDataProperty then y else t.value x y

/-- The universal data property must remain universal. Its values use the
    identity map. The empty property stays empty under the image operation. -/
def Transport.interpretation : Interpretation dm :=
  { i with
    dataProperties := fun p x y => ∃ a, i.dataProperties p x a ∧ t.mapValue p x a = y
    topDataExt := fun x y => ⟨y, i.topDataExt x y, by simp [Transport.mapValue]⟩
    bottomDataExt := fun _ _ ⟨a, ha, _⟩ => i.bottomDataExt _ a ha }

def Transport.rangeCompatible (p : IRI) (r : DataRange) : Prop :=
  ∀ x y, i.dataProperties p x y → (dataHolds i (t.mapValue p x y) r ↔ dataHolds i y r)

def Transport.literalCompatible (p : IRI) (l : Literal) : Prop :=
  ∀ x y, i.dataProperties p x y →
    (t.mapValue p x y = i.literalValue l ↔ y = i.literalValue l)

private theorem Transport.mapped_injective {p : IRI} {x : i.Object} {a b : i.Data}
    (ha : i.dataProperties p x a) (hb : i.dataProperties p x b)
    (he : t.mapValue p x a = t.mapValue p x b) : a = b := by
  by_cases hp : p = topDataProperty
  · simpa [Transport.mapValue, hp] using he
  · exact t.injectiveOnEdges hp hp ha hb (by simpa [Transport.mapValue, hp] using he)

private theorem atLeast_congr {α : Type} {n : Nat} {P Q : α → Prop}
    (h : ∀ x, P x ↔ Q x) : AtLeast n P ↔ AtLeast n Q :=
  ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => (h y).mp (hp y hy)⟩,
   fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => (h y).mpr (hp y hy)⟩⟩

private theorem atLeast_map {α : Type} {n : Nat} {P Q : α → Prop} (f : α → α)
    (mapGood : ∀ a, P a → Q (f a))
    (inj : ∀ a b, P a → P b → f a = f b → a = b) :
    AtLeast n P → AtLeast n Q := by
  rintro ⟨xs, hl, hn, hp⟩
  refine ⟨xs.map f, by simpa using hl, ?_, ?_⟩
  · exact List.pairwise_map.mpr
      (hn.imp_of_mem fun ha hb hne he => hne (inj _ _ (hp _ ha) (hp _ hb) he))
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact mapGood a (hp a ha)

private theorem atLeast_image_iff {α : Type} {n : Nat} {P : α → Prop} (f : α → α)
    (inj : ∀ a b, P a → P b → f a = f b → a = b) :
    AtLeast n (fun b => ∃ a, P a ∧ f a = b) ↔ AtLeast n P := by
  classical
  let Q := fun b => ∃ a, P a ∧ f a = b
  let g := fun b => if h : Q b then Classical.choose h else b
  have hg (b : α) (hb : Q b) : P (g b) ∧ f (g b) = b := by
    simpa only [g, dite_eq_left hb] using Classical.choose_spec hb
  exact ⟨atLeast_map g (fun b hb => (hg b hb).1) fun a b ha hb he =>
    (hg a ha).2.symm.trans ((congrArg f he).trans (hg b hb).2),
    atLeast_map f (fun a ha => ⟨a, ha, rfl⟩) inj⟩

@[simp] theorem Transport.dataHolds_unchanged (y : i.Data) (r : DataRange) :
    dataHolds t.interpretation y r ↔ dataHolds i y r := by
  induction r <;> simp only [dataHolds, *] <;> rfl

theorem Transport.dataValue_iff {p : IRI} {l : Literal} (h : t.literalCompatible p l) (x : i.Object) :
    t.interpretation.dataProperties p x (i.literalValue l) ↔
      i.dataProperties p x (i.literalValue l) := by
  constructor
  · rintro ⟨a, ha, he⟩
    exact ((h x a ha).mp he) ▸ ha
  · intro ha
    exact ⟨_, ha, (h x _ ha).mpr rfl⟩

private theorem Transport.qualified_image {p : IRI} {r : DataRange} (h : t.rangeCompatible p r)
    (x : i.Object) (y : i.Data) :
    (t.interpretation.dataProperties p x y ∧ dataHolds t.interpretation y r) ↔
      ∃ a, (i.dataProperties p x a ∧ dataHolds i a r) ∧ t.mapValue p x a = y := by
  rw [t.dataHolds_unchanged]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hr⟩
    exact ⟨a, ⟨ha, (h x a ha).mp hr⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hr⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (h x a ha).mpr hr⟩

private theorem Transport.qualified_atLeast {p : IRI} {r : DataRange} (h : t.rangeCompatible p r)
    (x : i.Object) (n : Nat) :
    AtLeast n (fun y => t.interpretation.dataProperties p x y ∧
      dataHolds t.interpretation y r) ↔
    AtLeast n (fun y => i.dataProperties p x y ∧ dataHolds i y r) :=
  (atLeast_congr (t.qualified_image h x)).trans
    (atLeast_image_iff (t.mapValue p x) fun _ _ ha hb => t.mapped_injective ha.1 hb.1)

/-- The restrictions needed are exactly those observed by data constructors in
    the class expression, including qualifiers nested inside object expressions. -/
def Transport.classCompatible (t : Transport i) : ClassExpr → Prop
  | .complement c | .objectSome _ c | .objectAll _ c | .objectMin _ _ c |
    .objectMax _ _ c | .objectExact _ _ c => t.classCompatible c
  | .intersection a b | .union a b => t.classCompatible a ∧ t.classCompatible b
  | .dataSome p r | .dataAll p r | .dataMin _ p r | .dataMax _ p r |
    .dataExact _ p r => t.rangeCompatible p r
  | .dataValue p l => t.literalCompatible p l
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ => True

theorem Transport.classHolds_iff {c : ClassExpr} (h : t.classCompatible c) (x : i.Object) :
    classHolds t.interpretation x c ↔ classHolds i x c := by
  induction c generalizing x with
  | named _ | oneOf _ | objectValue _ _ | objectSelf _ => rfl
  | complement c ih => exact not_congr (ih h x)
  | intersection a b ia ib => exact and_congr (ia h.1 x) (ib h.2 x)
  | union a b ia ib => exact or_congr (ia h.1 x) (ib h.2 x)
  | objectSome p c ih => exact exists_congr fun y => and_congr Iff.rfl (ih h y)
  | objectAll p c ih => exact forall_congr' fun y => imp_congr Iff.rfl (ih h y)
  | objectMin n p c ih => exact atLeast_congr fun y => and_congr Iff.rfl (ih h y)
  | objectMax n p c ih => exact not_congr (atLeast_congr fun y => and_congr Iff.rfl (ih h y))
  | objectExact n p c ih =>
    have hw (k : Nat) : AtLeast k (fun y => objectHolds t.interpretation p x y ∧
        classHolds t.interpretation y c) ↔ AtLeast k (fun y => objectHolds i p x y ∧
        classHolds i y c) := atLeast_congr fun y => and_congr Iff.rfl (ih h y)
    exact and_congr (hw n) (not_congr (hw (n + 1)))
  | dataValue p l => exact t.dataValue_iff h x
  | dataSome p r =>
    change (∃ y, t.interpretation.dataProperties p x y ∧ dataHolds t.interpretation y r) ↔
      ∃ a, i.dataProperties p x a ∧ dataHolds i a r
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨a, ha, _⟩ := (t.qualified_image h x y).mp hy
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨_, (t.qualified_image h x _).mpr ⟨a, ha, rfl⟩⟩
  | dataAll p r =>
    constructor
    · intro hall a ha
      exact (h x a ha).mp ((t.dataHolds_unchanged _ _).mp (hall _ ⟨a, ha, rfl⟩))
    · intro hall y ⟨a, ha, he⟩
      rw [← he]
      exact (t.dataHolds_unchanged _ _).mpr ((h x a ha).mpr (hall a ha))
  | dataMin n p r => exact t.qualified_atLeast h x n
  | dataMax n p r => exact not_congr (t.qualified_atLeast h x (n + 1))
  | dataExact n p r =>
    exact and_congr (t.qualified_atLeast h x n) (not_congr (t.qualified_atLeast h x (n + 1)))

private theorem Transport.rolePath_iff (ps : List ObjectProperty) (x y : i.Object) :
    rolePath t.interpretation ps x y ↔ rolePath i ps x y := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    exact exists_congr fun z => and_congr Iff.rfl (ih z)

private theorem Transport.moveSubData {p q : IRI}
    (compatible : p ≠ topDataProperty ∨ q = topDataProperty)
    (h : axiomHolds i (.subDataProperty p q)) :
    axiomHolds t.interpretation (.subDataProperty p q) := by
  intro x y hy
  by_cases hq : q = topDataProperty
  · subst q
    exact t.interpretation.topDataExt x y
  · have hp := compatible.resolve_right hq
    obtain ⟨a, ha, he⟩ := hy
    refine ⟨a, h x a ha, ?_⟩
    simpa [Transport.mapValue, hp, hq] using he

private theorem Transport.disjointData {p q : IRI}
    (h : ∀ x y, ¬ (i.dataProperties p x y ∧ i.dataProperties q x y)) :
    ∀ x y, ¬ (t.interpretation.dataProperties p x y ∧
      t.interpretation.dataProperties q x y) := by
  rintro x _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, he⟩⟩
  by_cases hp : p = topDataProperty
  · subst p
    exact h x b ⟨i.topDataExt x b, hb⟩
  by_cases hq : q = topDataProperty
  · subst q
    exact h x a ⟨ha, i.topDataExt x a⟩
  have eq : b = a := t.injectiveOnEdges hq hp hb ha
    (by simpa [Transport.mapValue, hp, hq] using he)
  exact h x a ⟨ha, eq ▸ hb⟩

/-- A shared image value on a key must come from a shared source value.
    Unlike ordinary edge injectivity, this compares two different subjects. -/
def Transport.keyCompatible (p : IRI) : Prop :=
  ∀ x y a b, i.dataProperties p x a → i.dataProperties p y b →
    t.mapValue p x a = t.mapValue p y b → a = b

/-- Model requirements of data transport, expressed per axiom. Range axioms
    need only preservation in the forward direction. Class expressions used
    in an axiom need equivalence because they can occur under negation. -/
def Transport.axiomCompatible : Axiom → Prop
  | .subClassOf a b => t.classCompatible a ∧ t.classCompatible b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
    ∀ c ∈ cs, t.classCompatible c
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c |
    .classAssertion c _ => t.classCompatible c
  | .subDataProperty p q => p ≠ topDataProperty ∨ q = topDataProperty
  | .equivalentDataProperties ps =>
    ∀ p ∈ ps, ∀ q ∈ ps, p ≠ topDataProperty ∨ q = topDataProperty
  | .dataPropertyRange p r =>
    ∀ x y, i.dataProperties p x y → dataHolds i y r → dataHolds i (t.mapValue p x y) r
  | .hasKey c _ ps => t.classCompatible c ∧ ∀ p ∈ ps, t.keyCompatible p
  | .dataAssertion p _ l | .negativeDataAssertion p _ l => t.literalCompatible p l
  | _ => True

private theorem Transport.disjointClasses {cs : List ClassExpr}
    (h : ∀ c ∈ cs, t.classCompatible c)
    (old : cs.Pairwise fun a b => ∀ x, ¬ (classHolds i x a ∧ classHolds i x b)) :
    cs.Pairwise fun a b => ∀ x,
      ¬ (classHolds t.interpretation x a ∧ classHolds t.interpretation x b) :=
  old.imp_of_mem fun ha hb hab x ⟨hx, hy⟩ =>
    hab x ⟨(t.classHolds_iff (h _ ha) x).mp hx, (t.classHolds_iff (h _ hb) x).mp hy⟩

theorem Transport.axiomHolds {a : Axiom} (hc : t.axiomCompatible a)
    (old : OWL2.axiomHolds i a) : OWL2.axiomHolds t.interpretation a := by
  cases a with
  | subClassOf a b =>
    exact fun x h => (t.classHolds_iff hc.2 x).mpr (old x ((t.classHolds_iff hc.1 x).mp h))
  | equivalentClasses cs =>
    exact fun a ha b hb x => (t.classHolds_iff (hc _ ha) x).trans
      ((old a ha b hb x).trans (t.classHolds_iff (hc _ hb) x).symm)
  | disjointClasses cs => exact t.disjointClasses hc old
  | disjointUnion hd cs =>
    exact ⟨fun x => (old.1 x).trans (exists_congr fun c =>
      and_congr_right fun hm => (t.classHolds_iff (hc _ hm) x).symm),
      t.disjointClasses hc old.2⟩
  | objectPropertyDomain p c =>
    exact fun x y he => (t.classHolds_iff hc x).mpr (old x y he)
  | objectPropertyRange p c =>
    exact fun x y he => (t.classHolds_iff hc y).mpr (old x y he)
  | subObjectPropertyChain ps p =>
    exact fun x y he => old x y ((t.rolePath_iff ps x y).mp he)
  | subDataProperty p q => exact t.moveSubData hc old
  | equivalentDataProperties ps =>
    intro p hp q hq x y
    exact ⟨t.moveSubData (hc p hp q hq) (fun x y => (old p hp q hq x y).mp) x y,
      t.moveSubData (hc q hq p hp) (fun x y => (old p hp q hq x y).mpr) x y⟩
  | disjointDataProperties ps => exact old.imp (fun h => t.disjointData h)
  | dataPropertyDomain p c =>
    rintro x _ ⟨y, he, _⟩
    exact (t.classHolds_iff hc x).mpr (old x y he)
  | dataPropertyRange p r =>
    rintro x _ ⟨y, he, rfl⟩
    exact (t.dataHolds_unchanged _ r).mpr (hc x y he (old x y he))
  | functionalDataProperty p =>
    rintro x _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [old x a b ha hb]
  | datatypeDefinition p r =>
    exact fun y => (old y).trans (t.dataHolds_unchanged y r).symm
  | hasKey c ps qs =>
    intro x y hx hy hnx hny hps hqs
    apply old x y ((t.classHolds_iff hc.1 x).mp hx) ((t.classHolds_iff hc.1 y).mp hy)
      hnx hny hps
    intro p hp
    obtain ⟨_, ⟨a, ha, rfl⟩, ⟨b, hb, he⟩⟩ := hqs p hp
    exact ⟨a, ha, (hc.2 p hp y x b a hb ha he) ▸ hb⟩
  | classAssertion c a => exact (t.classHolds_iff hc _).mpr old
  | dataAssertion p a l => exact (t.dataValue_iff hc _).mpr old
  | negativeDataAssertion p a l => exact (not_congr (t.dataValue_iff hc _)).mpr old
  | _ => exact old

theorem Transport.satisfies {o : Ontology} (hc : ∀ a ∈ o, t.axiomCompatible a)
    (old : OWL2.satisfies i o) : OWL2.satisfies t.interpretation o :=
  fun a ha => t.axiomHolds (hc a ha) (old a ha)

#print axioms Transport.classHolds_iff
#print axioms Transport.satisfies

end Sabrina.OWL2.SWRL.DataTransport
