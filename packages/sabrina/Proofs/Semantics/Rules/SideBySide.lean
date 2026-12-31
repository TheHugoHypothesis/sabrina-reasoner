import Sabrina.Semantics.Rules.SideBySide
import Sabrina.Semantics.Rules.SWRLBuiltins

/-!
# A model of `beside o` stands beside a model of `o` with rules

`joined i₁ i₂` holds the objects of both interpretations with no edge between them; the
individuals are those of `i₁`. Under the conditions of `Sabrina.Semantics.Rules.SideBySide` it is a
model of `o` with the rules when `i₁` is one and `i₂` is a model of `beside o`
(`joined_satisfies`, `joined_rule`). So a named subsumption that `beside o` does not entail is not
entailed by `o` with the rules either, when these are consistent (`beside_of_entailsWithRules`).
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

variable {d : DatatypeMap}

/-! ## 1. The joined interpretation -/

section Joined

variable (i₁ i₂ : Interpretation d)

/-- The data of both: a value is the same on both sides, every other element is kept apart. -/
abbrev JoinedData : Type := i₁.Data ⊕ { y : i₂.Data // ¬ ∃ v, i₂.embedValue v = y }

open Classical in
/-- Where an element of the second data domain goes. -/
noncomputable def joinData (y : i₂.Data) : JoinedData i₁ i₂ :=
  if h : ∃ v, i₂.embedValue v = y then .inl (i₁.embedValue h.choose) else .inr ⟨y, h⟩

variable {i₁ i₂}

theorem joinData_value (v : d.Value) :
    joinData i₁ i₂ (i₂.embedValue v) = .inl (i₁.embedValue v) := by
  have h : ∃ w, i₂.embedValue w = i₂.embedValue v := ⟨v, rfl⟩
  unfold joinData
  rw [dite_eq_left h, i₂.embedValue_injective h.choose_spec]

theorem joinData_inj {x y : i₂.Data} (h : joinData i₁ i₂ x = joinData i₁ i₂ y) : x = y := by
  unfold joinData at h
  split at h <;> split at h
  · rename_i hx hy
    rw [← hx.choose_spec, ← hy.choose_spec, i₁.embedValue_injective (Sum.inl.inj h)]
  · cases h
  · cases h
  · exact congrArg Subtype.val (Sum.inr.inj h)

variable (i₁ i₂)

noncomputable def joined : Interpretation d where
  Object := i₁.Object ⊕ i₂.Object
  objectNonempty := i₁.objectNonempty.elim fun x => ⟨.inl x⟩
  Data := JoinedData i₁ i₂
  dataNonempty := i₁.dataNonempty.elim fun x => ⟨.inl x⟩
  embedValue v := .inl (i₁.embedValue v)
  embedValue_injective h := i₁.embedValue_injective (Sum.inl.inj h)
  classes c := fun
    | .inl x => i₁.classes c x
    | .inr x => i₂.classes c x
  objectProperties r x y := r = topObjectProperty ∨ match x, y with
    | .inl x, .inl y => i₁.objectProperties r x y
    | .inr x, .inr y => i₂.objectProperties r x y
    | _, _ => False
  dataProperties r x y := r = topDataProperty ∨ match x with
    | .inl x => ∃ z, i₁.dataProperties r x z ∧ y = .inl z
    | .inr x => ∃ z, i₂.dataProperties r x z ∧ y = joinData i₁ i₂ z
  individuals a := .inl (i₁.individuals a)
  datatypes r := fun
    | .inl y => i₁.datatypes r y
    | .inr y => i₂.datatypes r y.val
  literalValue l := .inl (i₁.literalValue l)
  lexicalAgreement l v h := congrArg Sum.inl (i₁.lexicalAgreement l v h)
  named := fun
    | .inl x => i₁.named x
    | .inr _ => False
  namedIndividual a := i₁.namedIndividual a
  thingExt x := by
    cases x
    · exact i₁.thingExt _
    · exact i₂.thingExt _
  nothingExt x := by
    cases x
    · exact i₁.nothingExt _
    · exact i₂.nothingExt _
  topObjectExt _ _ := .inl rfl
  bottomObjectExt x y h := by
    rcases h with h | h
    · exact absurd h (by decide)
    · cases x <;> cases y <;> simp only at h
      · exact i₁.bottomObjectExt _ _ h
      · exact i₂.bottomObjectExt _ _ h
  topDataExt _ _ := .inl rfl
  bottomDataExt x y h := by
    rcases h with h | h
    · exact absurd h (by decide)
    · cases x <;> simp only at h <;> obtain ⟨z, hz, _⟩ := h
      · exact i₁.bottomDataExt _ _ hz
      · exact i₂.bottomDataExt _ _ hz
  literalDatatypeExt y := by
    cases y
    · exact i₁.literalDatatypeExt _
    · exact i₂.literalDatatypeExt _
  datatypeAgreement r hr y := by
    cases y with
    | inl y =>
      refine (i₁.datatypeAgreement r hr y).trans ⟨?_, ?_⟩
      · rintro ⟨v, hv, h⟩; exact ⟨v, hv, congrArg _ h⟩
      · rintro ⟨v, hv, h⟩; exact ⟨v, hv, Sum.inl.inj h⟩
    | inr y =>
      refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => by cases h⟩
      obtain ⟨v, _, hv⟩ := (i₂.datatypeAgreement r hr y.val).mp h
      exact absurd ⟨v, hv⟩ y.property

end Joined

/-! ## 2. Each side keeps what it says -/

theorem atLeast_image {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    {p : α → Prop} {q : β → Prop} (h : ∀ y, q y ↔ ∃ x, p x ∧ y = f x) (n : Nat) :
    AtLeast n q ↔ AtLeast n p := by
  constructor
  · rintro ⟨ys, hl, hn, hq⟩
    have : ∃ xs : List α, xs.map f = ys ∧ ∀ x ∈ xs, p x := by
      clear hl hn
      induction ys with
      | nil => exact ⟨[], rfl, by simp⟩
      | cons y ys ih =>
        obtain ⟨xs, hxs, hp⟩ := ih fun z hz => hq z (List.mem_cons_of_mem _ hz)
        obtain ⟨x, hx, rfl⟩ := (h y).mp (hq y List.mem_cons_self)
        refine ⟨x :: xs, by rw [List.map_cons, hxs], fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hx
        · exact hp z hz
    obtain ⟨xs, rfl, hp⟩ := this
    refine ⟨xs, by simpa using hl, ?_, hp⟩
    exact (List.pairwise_map.mp hn).imp fun hne he => hne (congrArg f he)
  · rintro ⟨xs, hl, hn, hp⟩
    refine ⟨xs.map f, by simpa using hl, ?_, fun y hy => ?_⟩
    · exact List.pairwise_map.mpr (hn.imp fun hne he => hne (hf _ _ he))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (h _).mpr ⟨x, hp x hx, rfl⟩

/-- `i` is a part of `j` along `f` and `g`: no edge leaves it, and it reads data ranges alike. -/
structure PartOf (kT : IRI → Bool) (kL : Literal → Bool) (i j : Interpretation d)
    (f : i.Object → j.Object) (g : i.Data → j.Data) : Prop where
  inj : ∀ x y, f x = f y → x = y
  dinj : ∀ x y, g x = g y → x = y
  cls : ∀ c x, j.classes c (f x) ↔ i.classes c x
  obj : ∀ r, roleApart r = true → ∀ x y, objectHolds j r (f x) y ↔ ∃ z, objectHolds i r x z ∧ y = f z
  dat : ∀ r, r ≠ topDataProperty → ∀ x y,
    j.dataProperties r (f x) y ↔ ∃ z, i.dataProperties r x z ∧ y = g z
  rng : ∀ t, rangeApart kT kL t = true → ∀ y, dataHolds j (g y) t ↔ dataHolds i y t
  lit : ∀ l, kL l = true → j.literalValue l = g (i.literalValue l)

/-- What a class expression says on a side: itself where the individuals are, else `besideClass`. -/
def sideClass : Bool → ClassExpr → ClassExpr
  | true => id
  | false => besideClass

section Part

variable {kT : IRI → Bool} {kL : Literal → Bool} {i j : Interpretation d}
  {f : i.Object → j.Object} {g : i.Data → j.Data}

theorem PartOf.obj' (P : PartOf kT kL i j f g) {r : ObjectProperty} (hr : roleApart r = true)
    (x y : i.Object) : objectHolds j r (f x) (f y) ↔ objectHolds i r x y := by
  rw [P.obj r hr]
  exact ⟨fun ⟨z, hz, h⟩ => P.inj _ _ h ▸ hz, fun h => ⟨y, h, rfl⟩⟩

theorem PartOf.dat' (P : PartOf kT kL i j f g) {r : IRI} (hr : r ≠ topDataProperty)
    (x : i.Object) (y : i.Data) :
    j.dataProperties r (f x) (g y) ↔ i.dataProperties r x y := by
  rw [P.dat r hr]
  exact ⟨fun ⟨z, hz, h⟩ => P.dinj _ _ h ▸ hz, fun h => ⟨y, h, rfl⟩⟩

theorem PartOf.classHolds_iff (P : PartOf kT kL i j f g) (b : Bool)
    (hind : ∀ a x, j.individuals a = f x ↔ b = true ∧ i.individuals a = x) :
    ∀ c, classApart kT kL c = true → ∀ x,
      (classHolds j (f x) c ↔ classHolds i x (sideClass b c)) := by
  have hO : ∀ {r : ObjectProperty} {c : ClassExpr}, roleApart r = true →
      (∀ x, classHolds j (f x) c ↔ classHolds i x (sideClass b c)) → ∀ (x : i.Object) (n : Nat),
      (AtLeast n (fun y => objectHolds j r (f x) y ∧ classHolds j y c) ↔
        AtLeast n (fun y => objectHolds i r x y ∧ classHolds i y (sideClass b c))) := by
    intro r c hr ih x n
    refine atLeast_image f P.inj (fun y => ⟨?_, ?_⟩) n
    · rintro ⟨h1, h2⟩
      obtain ⟨z, hz, rfl⟩ := (P.obj r hr x y).mp h1
      exact ⟨z, ⟨hz, (ih z).mp h2⟩, rfl⟩
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨(P.obj' hr x z).mpr h1, (ih z).mpr h2⟩
  have hD : ∀ {r : IRI} {t : DataRange}, r ≠ topDataProperty → rangeApart kT kL t = true →
      ∀ (x : i.Object) (n : Nat),
      (AtLeast n (fun y => j.dataProperties r (f x) y ∧ dataHolds j y t) ↔
        AtLeast n (fun y => i.dataProperties r x y ∧ dataHolds i y t)) := by
    intro r t hr ht x n
    refine atLeast_image g P.dinj (fun y => ⟨?_, ?_⟩) n
    · rintro ⟨h1, h2⟩
      obtain ⟨z, hz, rfl⟩ := (P.dat r hr x y).mp h1
      exact ⟨z, ⟨hz, (P.rng t ht z).mp h2⟩, rfl⟩
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨(P.dat' hr x z).mpr h1, (P.rng t ht z).mpr h2⟩
  intro c
  induction c with
  | named c =>
    intro _ x
    have : sideClass b (.named c) = .named c := by cases b <;> rfl
    rw [this]; exact P.cls c x
  | complement c ih =>
    intro h x
    have : sideClass b (.complement c) = .complement (sideClass b c) := by cases b <;> rfl
    rw [this]; exact not_congr (ih h x)
  | intersection a c iha ihc =>
    intro h x
    simp only [classApart, Bool.and_eq_true] at h
    have : sideClass b (.intersection a c) = .intersection (sideClass b a) (sideClass b c) := by
      cases b <;> rfl
    rw [this]; exact and_congr (iha h.1 x) (ihc h.2 x)
  | union a c iha ihc =>
    intro h x
    simp only [classApart, Bool.and_eq_true] at h
    have : sideClass b (.union a c) = .union (sideClass b a) (sideClass b c) := by
      cases b <;> rfl
    rw [this]; exact or_congr (iha h.1 x) (ihc h.2 x)
  | oneOf as =>
    intro _ x
    cases b with
    | true => exact exists_congr fun a => and_congr_right fun _ => (hind a x).trans (by simp)
    | false =>
      refine ⟨fun ⟨a, _, h⟩ => ?_, fun h => absurd h (i.nothingExt x)⟩
      exact absurd ((hind a x).mp h).1 (by decide)
  | objectValue r a =>
    intro h x
    simp only [classApart] at h
    cases b with
    | true =>
      show objectHolds j r (f x) (j.individuals a) ↔ objectHolds i r x (i.individuals a)
      rw [(hind a _).mpr ⟨rfl, rfl⟩]; exact P.obj' h x _
    | false =>
      refine ⟨fun hh => ?_, fun hh => absurd hh (i.nothingExt x)⟩
      obtain ⟨z, _, hz⟩ := (P.obj r h x _).mp hh
      exact absurd ((hind a z).mp hz).1 (by decide)
  | objectSelf r =>
    intro h x
    have : sideClass b (.objectSelf r) = .objectSelf r := by cases b <;> rfl
    rw [this]; exact P.obj' h x x
  | objectSome r c ih =>
    intro h x
    simp only [classApart, Bool.and_eq_true] at h
    have : sideClass b (.objectSome r c) = .objectSome r (sideClass b c) := by cases b <;> rfl
    rw [this]
    constructor
    · rintro ⟨y, h1, h2⟩
      obtain ⟨z, hz, rfl⟩ := (P.obj r h.1 x y).mp h1
      exact ⟨z, hz, (ih h.2 z).mp h2⟩
    · rintro ⟨z, h1, h2⟩
      exact ⟨f z, (P.obj' h.1 x z).mpr h1, (ih h.2 z).mpr h2⟩
  | objectAll r c ih =>
    intro h x
    simp only [classApart, Bool.and_eq_true] at h
    have : sideClass b (.objectAll r c) = .objectAll r (sideClass b c) := by cases b <;> rfl
    rw [this]
    constructor
    · intro hh z hz
      exact (ih h.2 z).mp (hh _ ((P.obj' h.1 x z).mpr hz))
    · intro hh y hy
      obtain ⟨z, hz, rfl⟩ := (P.obj r h.1 x y).mp hy
      exact (ih h.2 z).mpr (hh z hz)
  | objectMin n r c ih =>
    intro h x
    simp only [classApart, Bool.and_eq_true] at h
    have : sideClass b (.objectMin n r c) = .objectMin n r (sideClass b c) := by cases b <;> rfl
    rw [this]; exact hO h.1 (ih h.2) x n
  | objectMax n r c ih =>
    intro h x
    simp only [classApart, Bool.and_eq_true] at h
    have : sideClass b (.objectMax n r c) = .objectMax n r (sideClass b c) := by cases b <;> rfl
    rw [this]; exact not_congr (hO h.1 (ih h.2) x (n+1))
  | objectExact n r c ih =>
    intro h x
    simp only [classApart, Bool.and_eq_true] at h
    have : sideClass b (.objectExact n r c) = .objectExact n r (sideClass b c) := by
      cases b <;> rfl
    rw [this]
    exact and_congr (hO h.1 (ih h.2) x n) (not_congr (hO h.1 (ih h.2) x (n+1)))
  | dataSome r t =>
    intro h x
    simp only [classApart, Bool.and_eq_true, bne_iff_ne] at h
    have : sideClass b (.dataSome r t) = .dataSome r t := by cases b <;> rfl
    rw [this]
    constructor
    · rintro ⟨y, h1, h2⟩
      obtain ⟨z, hz, rfl⟩ := (P.dat r h.1 x y).mp h1
      exact ⟨z, hz, (P.rng t h.2 z).mp h2⟩
    · rintro ⟨z, h1, h2⟩
      exact ⟨g z, (P.dat' h.1 x z).mpr h1, (P.rng t h.2 z).mpr h2⟩
  | dataAll r t =>
    intro h x
    simp only [classApart, Bool.and_eq_true, bne_iff_ne] at h
    have : sideClass b (.dataAll r t) = .dataAll r t := by cases b <;> rfl
    rw [this]
    constructor
    · intro hh z hz
      exact (P.rng t h.2 z).mp (hh _ ((P.dat' h.1 x z).mpr hz))
    · intro hh y hy
      obtain ⟨z, hz, rfl⟩ := (P.dat r h.1 x y).mp hy
      exact (P.rng t h.2 z).mpr (hh z hz)
  | dataValue r l =>
    intro h x
    simp only [classApart, Bool.and_eq_true, bne_iff_ne] at h
    have : sideClass b (.dataValue r l) = .dataValue r l := by cases b <;> rfl
    rw [this]
    show j.dataProperties r (f x) (j.literalValue l) ↔ _
    rw [P.lit l h.2]; exact P.dat' h.1 x _
  | dataMin n r t =>
    intro h x
    simp only [classApart, Bool.and_eq_true, bne_iff_ne] at h
    have : sideClass b (.dataMin n r t) = .dataMin n r t := by cases b <;> rfl
    rw [this]; exact hD h.1 h.2 x n
  | dataMax n r t =>
    intro h x
    simp only [classApart, Bool.and_eq_true, bne_iff_ne] at h
    have : sideClass b (.dataMax n r t) = .dataMax n r t := by cases b <;> rfl
    rw [this]; exact not_congr (hD h.1 h.2 x (n+1))
  | dataExact n r t =>
    intro h x
    simp only [classApart, Bool.and_eq_true, bne_iff_ne] at h
    have : sideClass b (.dataExact n r t) = .dataExact n r t := by cases b <;> rfl
    rw [this]; exact and_congr (hD h.1 h.2 x n) (not_congr (hD h.1 h.2 x (n+1)))

end Part

/-! ## 3. Both interpretations are parts of the joined one -/

section Sides

variable {kT : IRI → Bool} {kL : Literal → Bool} (i₁ i₂ : Interpretation d)

theorem joined_obj {r : ObjectProperty} (hr : roleApart r = true) (x y : i₁.Object ⊕ i₂.Object) :
    objectHolds (joined i₁ i₂) r x y ↔ match x, y with
      | .inl x, .inl y => objectHolds i₁ r x y
      | .inr x, .inr y => objectHolds i₂ r x y
      | _, _ => False := by
  cases r <;> simp only [roleApart, bne_iff_ne, ne_eq] at hr <;>
    cases x <;> cases y <;> simp [objectHolds, joined, hr]

theorem joined_left_range (t : DataRange) (y : i₁.Data) :
    dataHolds (joined i₁ i₂) (.inl y) t ↔ dataHolds i₁ y t := by
  induction t generalizing y with
  | datatype r => exact Iff.rfl
  | complement r ih => exact not_congr (ih y)
  | intersection a b iha ihb => exact and_congr (iha y) (ihb y)
  | union a b iha ihb => exact or_congr (iha y) (ihb y)
  | oneOf ls =>
    exact exists_congr fun l => and_congr_right fun _ => ⟨Sum.inl.inj, congrArg Sum.inl⟩
  | restriction t fs =>
    refine and_congr Iff.rfl (forall_congr' fun fc => forall_congr' fun _ => ?_)
    exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ⟨Sum.inl.inj, congrArg Sum.inl⟩

theorem joined_left : PartOf kT kL i₁ (joined i₁ i₂) Sum.inl Sum.inl where
  inj _ _ := Sum.inl.inj
  dinj _ _ := Sum.inl.inj
  cls _ _ := Iff.rfl
  obj r hr x y := by
    refine (joined_obj i₁ i₂ hr _ _).trans ?_
    cases y with
    | inl y => exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, h, e⟩ => Sum.inl.inj e ▸ h⟩
    | inr y => exact ⟨False.elim, fun ⟨_, _, e⟩ => by cases e⟩
  dat r hr x y := ⟨fun h => h.resolve_left hr, .inr⟩
  rng t _ y := joined_left_range i₁ i₂ t y
  lit _ _ := rfl

theorem joined_right (hT : ∀ t, kT t = true → d.builtin t ∨ t = literalDatatype)
    (hL : ∀ l, kL l = true → ∃ v, d.lexicalValue l = some v) :
    PartOf kT kL i₂ (joined i₁ i₂) Sum.inr (joinData i₁ i₂) where
  inj _ _ := Sum.inr.inj
  dinj _ _ := joinData_inj
  cls _ _ := Iff.rfl
  obj r hr x y := by
    refine (joined_obj i₁ i₂ hr _ _).trans ?_
    cases y with
    | inr y => exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, h, e⟩ => Sum.inr.inj e ▸ h⟩
    | inl y => exact ⟨False.elim, fun ⟨_, _, e⟩ => by cases e⟩
  dat r hr x y := ⟨fun h => h.resolve_left hr, .inr⟩
  lit l hl := by
    obtain ⟨v, hv⟩ := hL l hl
    rw [(joined i₁ i₂).lexicalAgreement l v hv, i₂.lexicalAgreement l v hv]
    exact (joinData_value v).symm
  rng t := by
    have hval : ∀ v y, (joined i₁ i₂).embedValue v = joinData i₁ i₂ y ↔ i₂.embedValue v = y :=
      fun v y => ⟨fun h => joinData_inj ((joinData_value v).trans h),
        fun h => h ▸ (joinData_value v).symm⟩
    have hbt : ∀ t, d.builtin t ∨ t = literalDatatype → ∀ y,
        ((joined i₁ i₂).datatypes t (joinData i₁ i₂ y) ↔ i₂.datatypes t y) := by
      rintro t (ht | rfl) y
      · exact ((joined i₁ i₂).datatypeAgreement t ht _).trans
          ((exists_congr fun v => and_congr_right fun _ => hval v y).trans
            (i₂.datatypeAgreement t ht y).symm)
      · exact iff_of_true ((joined i₁ i₂).literalDatatypeExt _) (i₂.literalDatatypeExt _)
    induction t with
    | datatype r => exact fun h y => hbt r (hT r h) y
    | complement r ih => exact fun h y => not_congr (ih h y)
    | intersection a b iha ihb =>
      intro h y
      simp only [rangeApart, Bool.and_eq_true] at h
      exact and_congr (iha h.1 y) (ihb h.2 y)
    | union a b iha ihb =>
      intro h y
      simp only [rangeApart, Bool.and_eq_true] at h
      exact or_congr (iha h.1 y) (ihb h.2 y)
    | oneOf ls =>
      intro h y
      refine exists_congr fun l => and_congr_right fun hl => ?_
      obtain ⟨v, hv⟩ := hL l (List.all_eq_true.mp h l hl)
      rw [(joined i₁ i₂).lexicalAgreement l v hv, i₂.lexicalAgreement l v hv]
      exact hval v y
    | restriction t fs =>
      intro h y
      refine and_congr (hbt t (hT t h) y) (forall_congr' fun fc => forall_congr' fun _ => ?_)
      exact exists_congr fun _ => exists_congr fun v => and_congr_right fun _ =>
        and_congr_right fun _ => hval v y

end Sides

/-! ## 4. The joined interpretation is a model -/

section Model

variable {kT : IRI → Bool} {kL : Literal → Bool} {i₁ i₂ : Interpretation d}

theorem joined_class_left {c : ClassExpr} (h : classApart kT kL c = true) (x : i₁.Object) :
    classHolds (joined i₁ i₂) (.inl x) c ↔ classHolds i₁ x c :=
  (joined_left (kT := kT) (kL := kL) i₁ i₂).classHolds_iff true
    (fun _ _ => ⟨fun h => ⟨rfl, Sum.inl.inj h⟩, fun h => congrArg Sum.inl h.2⟩) c h x

theorem joined_class_right (hT : ∀ t, kT t = true → d.builtin t ∨ t = literalDatatype)
    (hL : ∀ l, kL l = true → ∃ v, d.lexicalValue l = some v)
    {c : ClassExpr} (h : classApart kT kL c = true) (x : i₂.Object) :
    classHolds (joined i₁ i₂) (.inr x) c ↔ classHolds i₂ x (besideClass c) :=
  (joined_right (kT := kT) (kL := kL) i₁ i₂ hT hL).classHolds_iff false
    (fun _ _ => ⟨fun h => (Sum.inl_ne_inr h).elim, fun h => (Bool.false_ne_true h.1).elim⟩) c h x

theorem joined_data {r : IRI} (hr : r ≠ topDataProperty) (x : i₁.Object ⊕ i₂.Object)
    (y : JoinedData i₁ i₂) : (joined i₁ i₂).dataProperties r x y ↔ match x with
      | .inl x => ∃ z, i₁.dataProperties r x z ∧ y = .inl z
      | .inr x => ∃ z, i₂.dataProperties r x z ∧ y = joinData i₁ i₂ z :=
  ⟨fun h => h.resolve_left hr, .inr⟩

theorem joined_path {rs : List ObjectProperty} (h : rs.all roleApart = true)
    (x y : i₁.Object ⊕ i₂.Object) : rolePath (joined i₁ i₂) rs x y ↔ match x, y with
      | .inl x, .inl y => rolePath i₁ rs x y
      | .inr x, .inr y => rolePath i₂ rs x y
      | _, _ => False := by
  induction rs generalizing x with
  | nil => cases x <;> cases y <;> simp [rolePath, joined]
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    constructor
    · rintro ⟨z, h1, h2⟩
      have h1 := (joined_obj i₁ i₂ h.1 x z).mp h1
      have h2 := (ih h.2 z).mp h2
      cases x <;> cases z <;> cases y <;> simp only at h1 h2 ⊢ <;> exact ⟨_, h1, h2⟩
    · intro hh
      cases x <;> cases y <;> simp only at hh
      · obtain ⟨z, h1, h2⟩ := hh
        exact ⟨.inl z, (joined_obj i₁ i₂ h.1 _ _).mpr h1, (ih h.2 _).mpr h2⟩
      · obtain ⟨z, h1, h2⟩ := hh
        exact ⟨.inr z, (joined_obj i₁ i₂ h.1 _ _).mpr h1, (ih h.2 _).mpr h2⟩

theorem role_top_or {s : ObjectProperty} {b : Bool}
    (h : (s == .named topObjectProperty || b) = true) :
    (∀ x y, objectHolds (joined i₁ i₂) s x y) ∨ b = true := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · rw [eq_of_beq h]; exact .inl fun x y => (joined i₁ i₂).topObjectExt x y
  · exact .inr h

/-- An axiom holds in the joined interpretation when it holds in the first and its
    individual-free part holds in the second. -/
theorem joined_axiom (hT : ∀ t, kT t = true → d.builtin t ∨ t = literalDatatype)
    (hL : ∀ l, kL l = true → ∃ v, d.lexicalValue l = some v) {ax : Axiom}
    (ha : axiomApart kT kL ax = true) (h1 : axiomHolds i₁ ax)
    (h2 : ∀ b, besideAxiom ax = some b → axiomHolds i₂ b) : axiomHolds (joined i₁ i₂) ax := by
  have L := fun {c} h x => joined_class_left (i₁ := i₁) (i₂ := i₂) (kT := kT) (kL := kL) (c := c) h x
  have R := fun {c} h x => joined_class_right (i₁ := i₁) (i₂ := i₂) hT hL (c := c) h x
  have O := fun {r} h x y => joined_obj i₁ i₂ (r := r) h x y
  have D := fun {r} h x y => joined_data (i₁ := i₁) (i₂ := i₂) (r := r) h x y
  cases ax with
  | subClassOf a b =>
    simp only [axiomApart, Bool.and_eq_true] at ha
    have h2 := h2 _ rfl
    rintro (x | x) hx
    · exact (L ha.2 x).mpr (h1 x ((L ha.1 x).mp hx))
    · exact (R ha.2 x).mpr (h2 x ((R ha.1 x).mp hx))
  | equivalentClasses cs =>
    simp only [axiomApart, List.all_eq_true] at ha
    have h2 := h2 _ rfl
    rintro a hma b hmb (x | x)
    · exact (L (ha a hma) x).trans ((h1 a hma b hmb x).trans (L (ha b hmb) x).symm)
    · exact (R (ha a hma) x).trans ((h2 _ (List.mem_map_of_mem hma) _ (List.mem_map_of_mem hmb)
        x).trans (R (ha b hmb) x).symm)
  | disjointClasses cs =>
    simp only [axiomApart, List.all_eq_true] at ha
    have h2 := List.pairwise_map.mp (h2 _ rfl)
    refine (List.Pairwise.and h1 h2).imp_of_mem fun {a b} hma hmb h => ?_
    rintro (x | x) hx
    · exact h.1 x ⟨(L (ha a hma) x).mp hx.1, (L (ha b hmb) x).mp hx.2⟩
    · exact h.2 x ⟨(R (ha a hma) x).mp hx.1, (R (ha b hmb) x).mp hx.2⟩
  | disjointUnion n cs =>
    simp only [axiomApart, List.all_eq_true] at ha
    have h2 := h2 _ rfl
    refine ⟨?_, ?_⟩
    · rintro (x | x)
      · exact (h1.1 x).trans (exists_congr fun c => and_congr_right fun hc => (L (ha c hc) x).symm)
      · refine (h2.1 x).trans ⟨?_, ?_⟩
        · rintro ⟨c', hc', hx⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          exact ⟨c, hc, (R (ha c hc) x).mpr hx⟩
        · rintro ⟨c, hc, hx⟩
          exact ⟨_, List.mem_map_of_mem hc, (R (ha c hc) x).mp hx⟩
    · refine (List.Pairwise.and h1.2 (List.pairwise_map.mp h2.2)).imp_of_mem
        fun {a b} hma hmb h => ?_
      rintro (x | x) hx
      · exact h.1 x ⟨(L (ha a hma) x).mp hx.1, (L (ha b hmb) x).mp hx.2⟩
      · exact h.2 x ⟨(R (ha a hma) x).mp hx.1, (R (ha b hmb) x).mp hx.2⟩
  | subObjectProperty r s =>
    rcases role_top_or (i₁ := i₁) (i₂ := i₂) ha with ht | ha
    · exact fun x y _ => ht x y
    simp only [Bool.and_eq_true] at ha
    have h2 := h2 _ rfl
    intro x y h
    have h := (O ha.1 x y).mp h
    refine (O ha.2 x y).mpr ?_
    cases x <;> cases y <;> simp only at h ⊢
    · exact h1 _ _ h
    · exact h2 _ _ h
  | subObjectPropertyChain rs s =>
    rcases role_top_or (i₁ := i₁) (i₂ := i₂) ha with ht | ha
    · exact fun x y _ => ht x y
    simp only [Bool.and_eq_true] at ha
    have h2 := h2 _ rfl
    intro x y h
    have h := (joined_path ha.1 x y).mp h
    refine (O ha.2 x y).mpr ?_
    cases x <;> cases y <;> simp only at h ⊢
    · exact h1 _ _ h
    · exact h2 _ _ h
  | equivalentObjectProperties rs =>
    simp only [axiomApart, List.all_eq_true] at ha
    have h2 := h2 _ rfl
    intro r hr s hs x y
    refine (O (ha r hr) x y).trans (Iff.trans ?_ (O (ha s hs) x y).symm)
    cases x <;> cases y <;> simp only
    · exact h1 r hr s hs _ _
    · exact h2 r hr s hs _ _
  | disjointObjectProperties rs =>
    simp only [axiomApart, List.all_eq_true] at ha
    have h2 := h2 _ rfl
    refine (List.Pairwise.and h1 h2).imp_of_mem fun {r s} hr hs h x y hx => ?_
    have hr := (O (ha r hr) x y).mp hx.1
    have hs := (O (ha s hs) x y).mp hx.2
    cases x <;> cases y <;> simp only at hr hs
    · exact h.1 _ _ ⟨hr, hs⟩
    · exact h.2 _ _ ⟨hr, hs⟩
  | inverseObjectProperties r s =>
    simp only [axiomApart, Bool.and_eq_true] at ha
    have h2 := h2 _ rfl
    intro x y
    refine (O ha.1 x y).trans (Iff.trans ?_ (O ha.2 y x).symm)
    cases x <;> cases y <;> simp only
    · exact h1 _ _
    · exact h2 _ _
  | objectPropertyDomain r c =>
    simp only [axiomApart, Bool.and_eq_true] at ha
    have h2 := h2 _ rfl
    intro x y h
    have h := (O ha.1 x y).mp h
    cases x <;> cases y <;> simp only at h
    · exact (L ha.2 _).mpr (h1 _ _ h)
    · exact (R ha.2 _).mpr (h2 _ _ h)
  | objectPropertyRange r c =>
    simp only [axiomApart, Bool.and_eq_true] at ha
    have h2 := h2 _ rfl
    intro x y h
    have h := (O ha.1 x y).mp h
    cases x <;> cases y <;> simp only at h
    · exact (L ha.2 _).mpr (h1 _ _ h)
    · exact (R ha.2 _).mpr (h2 _ _ h)
  | functionalObjectProperty r =>
    have h2 := h2 _ rfl
    intro x y z hy hz
    have hy := (O ha x y).mp hy
    have hz := (O ha x z).mp hz
    cases x <;> cases y <;> cases z <;> simp only at hy hz
    · exact congrArg _ (h1 _ _ _ hy hz)
    · exact congrArg _ (h2 _ _ _ hy hz)
  | inverseFunctionalObjectProperty r =>
    have h2 := h2 _ rfl
    intro x y z hy hz
    have hy := (O ha y x).mp hy
    have hz := (O ha z x).mp hz
    cases x <;> cases y <;> cases z <;> simp only at hy hz
    · exact congrArg _ (h1 _ _ _ hy hz)
    · exact congrArg _ (h2 _ _ _ hy hz)
  | reflexiveObjectProperty r =>
    have h2 := h2 _ rfl
    rintro (x | x)
    · exact (O ha _ _).mpr (h1 x)
    · exact (O ha _ _).mpr (h2 x)
  | irreflexiveObjectProperty r =>
    have h2 := h2 _ rfl
    rintro (x | x) h
    · exact h1 x ((O ha _ _).mp h)
    · exact h2 x ((O ha _ _).mp h)
  | symmetricObjectProperty r =>
    have h2 := h2 _ rfl
    intro x y h
    have h := (O ha x y).mp h
    refine (O ha y x).mpr ?_
    cases x <;> cases y <;> simp only at h ⊢
    · exact h1 _ _ h
    · exact h2 _ _ h
  | asymmetricObjectProperty r =>
    have h2 := h2 _ rfl
    intro x y h h'
    have h := (O ha x y).mp h
    have h' := (O ha y x).mp h'
    cases x <;> cases y <;> simp only at h h'
    · exact h1 _ _ h h'
    · exact h2 _ _ h h'
  | transitiveObjectProperty r =>
    have h2 := h2 _ rfl
    intro x y z h h'
    have h := (O ha x y).mp h
    have h' := (O ha y z).mp h'
    refine (O ha x z).mpr ?_
    cases x <;> cases y <;> cases z <;> simp only at h h' ⊢
    · exact h1 _ _ _ h h'
    · exact h2 _ _ _ h h'
  | subDataProperty r s =>
    simp only [axiomApart, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne] at ha
    have h2 := h2 _ rfl
    rcases ha with rfl | ha
    · exact fun x y _ => (joined i₁ i₂).topDataExt x y
    intro x y h
    have h := (D ha.1 x y).mp h
    refine (D ha.2 x y).mpr ?_
    cases x <;> simp only at h ⊢ <;> obtain ⟨z, hz, e⟩ := h
    · exact ⟨z, h1 _ _ hz, e⟩
    · exact ⟨z, h2 _ _ hz, e⟩
  | equivalentDataProperties rs =>
    simp only [axiomApart, List.all_eq_true, bne_iff_ne] at ha
    have h2 := h2 _ rfl
    intro r hr s hs x y
    refine (D (ha r hr) x y).trans (Iff.trans ?_ (D (ha s hs) x y).symm)
    cases x <;> simp only
    · exact exists_congr fun z => and_congr_left fun _ => h1 r hr s hs _ _
    · exact exists_congr fun z => and_congr_left fun _ => h2 r hr s hs _ _
  | disjointDataProperties rs =>
    simp only [axiomApart, List.all_eq_true, bne_iff_ne] at ha
    have h2 := h2 _ rfl
    refine (List.Pairwise.and h1 h2).imp_of_mem fun {r s} hr hs h x y hx => ?_
    have hr := (D (ha r hr) x y).mp hx.1
    have hs := (D (ha s hs) x y).mp hx.2
    cases x <;> simp only at hr hs <;> obtain ⟨z, hz, rfl⟩ := hr <;> obtain ⟨w, hw, e⟩ := hs
    · exact h.1 _ _ ⟨hz, Sum.inl.inj e ▸ hw⟩
    · exact h.2 _ _ ⟨hz, joinData_inj e ▸ hw⟩
  | dataPropertyDomain r c =>
    simp only [axiomApart, Bool.and_eq_true, bne_iff_ne] at ha
    have h2 := h2 _ rfl
    intro x y h
    have h := (D ha.1 x y).mp h
    cases x <;> simp only at h <;> obtain ⟨z, hz, _⟩ := h
    · exact (L ha.2 _).mpr (h1 _ _ hz)
    · exact (R ha.2 _).mpr (h2 _ _ hz)
  | dataPropertyRange r t =>
    simp only [axiomApart, Bool.and_eq_true, bne_iff_ne] at ha
    have h2 := h2 _ rfl
    intro x y h
    have h := (D ha.1 x y).mp h
    cases x <;> simp only at h <;> obtain ⟨z, hz, rfl⟩ := h
    · exact (joined_left_range i₁ i₂ t z).mpr (h1 _ _ hz)
    · exact ((joined_right i₁ i₂ hT hL).rng t ha.2 z).mpr (h2 _ _ hz)
  | functionalDataProperty r =>
    simp only [axiomApart, bne_iff_ne] at ha
    have h2 := h2 _ rfl
    intro x y z hy hz
    have hy := (D ha x y).mp hy
    have hz := (D ha x z).mp hz
    cases x <;> simp only at hy hz <;> obtain ⟨v, hv, rfl⟩ := hy <;> obtain ⟨w, hw, rfl⟩ := hz
    · exact congrArg _ (h1 _ _ _ hv hw)
    · exact congrArg _ (h2 _ _ _ hv hw)
  | datatypeDefinition r t => simp [axiomApart] at ha
  | hasKey c rs ds =>
    simp only [axiomApart, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at ha
    rintro (x | x) (y | y) hx hy nx ny ho hd
    · refine congrArg _ (h1 x y ((L ha.1.1 x).mp hx) ((L ha.1.1 y).mp hy) nx ny
        (fun r hr => ?_) (fun r hr => ?_))
      · obtain ⟨z | z, nz, hz1, hz2⟩ := ho r hr
        · exact ⟨z, nz, (O (ha.1.2 r hr) _ _).mp hz1, (O (ha.1.2 r hr) _ _).mp hz2⟩
        · exact nz.elim
      · obtain ⟨z, hz1, hz2⟩ := hd r hr
        obtain ⟨v, hv, rfl⟩ := (D (ha.2 r hr) _ _).mp hz1
        obtain ⟨w, hw, e⟩ := (D (ha.2 r hr) _ _).mp hz2
        exact ⟨v, hv, Sum.inl.inj e ▸ hw⟩
    · exact ny.elim
    · exact nx.elim
    · exact nx.elim
  | sameIndividuals as => exact fun a ha b hb => congrArg Sum.inl (h1 a ha b hb)
  | differentIndividuals as => exact h1.imp fun h e => h (Sum.inl.inj e)
  | classAssertion c a => exact (L ha _).mpr h1
  | objectAssertion r a b => exact (O ha _ _).mpr h1
  | negativeObjectAssertion r a b => exact fun h => h1 ((O ha _ _).mp h)
  | dataAssertion r a l =>
    simp only [axiomApart, bne_iff_ne] at ha
    exact (D ha _ _).mpr ⟨_, h1, rfl⟩
  | negativeDataAssertion r a l =>
    simp only [axiomApart, bne_iff_ne] at ha
    intro h
    obtain ⟨z, hz, e⟩ := (D ha _ _).mp h
    exact h1 (Sum.inl.inj e ▸ hz)

/-- `joined` is a model of `o` when `i₁` is one and `i₂` is a model of `beside o`. -/
theorem joined_satisfies (hT : ∀ t, kT t = true → d.builtin t ∨ t = literalDatatype)
    (hL : ∀ l, kL l = true → ∃ v, d.lexicalValue l = some v) {o : Ontology}
    (ha : o.all (axiomApart kT kL) = true) (h1 : satisfies i₁ o) (h2 : satisfies i₂ (beside o)) :
    satisfies (joined i₁ i₂) o := fun ax hax =>
  joined_axiom hT hL (List.all_eq_true.mp ha ax hax) (h1 ax hax) fun _ hb =>
    h2 _ (List.mem_filterMap.mpr ⟨ax, hax, hb⟩)

end Model

/-! ## 5. The rules see the individuals only -/

section Rules

variable {kT : IRI → Bool} {kL : Literal → Bool} {i₁ i₂ : Interpretation realDatatypeMap}

theorem joined_builtin (b : IRI) (xs : List i₁.Data) :
    realBuiltinSem (joined i₁ i₂) b (xs.map Sum.inl) ↔ realBuiltinSem i₁ b xs := by
  have hv : ∀ (v : RealValue) (x : i₁.Data),
      (joined i₁ i₂).embedValue v = Sum.inl x ↔ i₁.embedValue v = x :=
    fun v x => ⟨Sum.inl.inj, congrArg Sum.inl⟩
  have hs : ∀ f (x y : i₁.Data), stringFacetRelation (joined i₁ i₂) f (Sum.inl x) (Sum.inl y) ↔
      stringFacetRelation i₁ f x y := fun f x y =>
    exists_congr fun u => exists_congr fun v => and_congr (hv u y) (and_congr_left fun _ => hv v x)
  unfold realBuiltinSem
  split
  · rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp only [List.map]
    exact ⟨Sum.inl.inj, congrArg Sum.inl⟩
  split
  · rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp only [List.map]
    exact not_congr ⟨Sum.inl.inj, congrArg Sum.inl⟩
  split
  · rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp only [List.map]
    exact exists_congr fun u => exists_congr fun v =>
      and_congr (hv u x) (and_congr_left fun _ => hv v y)
  split
  · rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp only [List.map]
    exact hs _ _ _
  split
  · rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp only [List.map]
    exact hs _ _ _
  · refine exists_congr fun vs => and_congr_left fun _ => ?_
    have : vs.map (fun v => (joined i₁ i₂).embedValue (.inl v)) =
        (vs.map fun v => i₁.embedValue (.inl v)).map Sum.inl := by
      rw [List.map_map]; rfl
    rw [this]
    exact ⟨fun h => (List.map_inj_right fun _ _ => Sum.inl.inj).mp h, fun h => congrArg _ h⟩

theorem mem_dedup {a : IRI} {l : List IRI} : a ∈ l.eraseDups ↔ a ∈ l := by simp

/-- An atom whose variables stand for objects and data of the first side reads the same there. -/
theorem joined_atom {a : SWRLAtom} (ha : atomApart kT kL a = true)
    {σI : IRI → (joined i₁ i₂).Object} {σD : IRI → (joined i₁ i₂).Data}
    {τI : IRI → i₁.Object} {τD : IRI → i₁.Data}
    (hI : ∀ v ∈ a.iVars, σI v = .inl (τI v)) (hD : ∀ v ∈ a.dVars, σD v = .inl (τD v)) :
    atomHolds realBuiltinSem (joined i₁ i₂) σI σD a ↔ atomHolds realBuiltinSem i₁ τI τD a := by
  have eI : ∀ b : IArg, (∀ v ∈ b.vars, σI v = .inl (τI v)) →
      evalIArg (joined i₁ i₂) σI b = .inl (evalIArg i₁ τI b) := by
    intro b hb
    cases b with
    | var v => exact hb v List.mem_cons_self
    | ind a => rfl
  have eD : ∀ b : DArg, (∀ v ∈ b.vars, σD v = .inl (τD v)) →
      evalDArg (joined i₁ i₂) σD b = .inl (evalDArg i₁ τD b) := by
    intro b hb
    cases b with
    | var v => exact hb v List.mem_cons_self
    | lit l => rfl
  have P := joined_left (kT := kT) (kL := kL) i₁ i₂
  cases a with
  | classAtom c b =>
    simp only [atomHolds]; rw [eI b hI]; exact joined_class_left ha _
  | dataRangeAtom t b =>
    simp only [atomHolds]; rw [eD b hD]; exact joined_left_range i₁ i₂ t _
  | objectPropertyAtom r b c =>
    simp only [atomHolds]
    rw [eI b fun v hv => hI v (mem_dedup.mpr (List.mem_append_left _ hv)),
      eI c fun v hv => hI v (mem_dedup.mpr (List.mem_append_right _ hv))]
    exact P.obj' ha _ _
  | dataPropertyAtom p b c =>
    simp only [atomApart, bne_iff_ne] at ha
    simp only [atomHolds]; rw [eI b hI, eD c hD]; exact P.dat' ha _ _
  | sameIndividualAtom b c =>
    simp only [atomHolds]
    rw [eI b fun v hv => hI v (mem_dedup.mpr (List.mem_append_left _ hv)),
      eI c fun v hv => hI v (mem_dedup.mpr (List.mem_append_right _ hv))]
    exact ⟨Sum.inl.inj, congrArg Sum.inl⟩
  | differentIndividualsAtom b c =>
    simp only [atomHolds]
    rw [eI b fun v hv => hI v (mem_dedup.mpr (List.mem_append_left _ hv)),
      eI c fun v hv => hI v (mem_dedup.mpr (List.mem_append_right _ hv))]
    exact not_congr ⟨Sum.inl.inj, congrArg Sum.inl⟩
  | builtinAtom b args =>
    have : args.map (evalDArg (joined i₁ i₂) σD) = (args.map (evalDArg i₁ τD)).map Sum.inl := by
      rw [List.map_map]
      exact List.map_congr_left fun c hc => eD c fun v hv =>
        hD v (mem_dedup.mpr (List.mem_flatMap.mpr ⟨c, hc, hv⟩))
    simp only [atomHolds]; rw [this]; exact joined_builtin b _

theorem joined_rule {N : List IRI} {r : SWRLRule} (hr : ruleApart kT kL r = true)
    (h : satisfiesDLSafeRule realBuiltinSem N i₁ r) :
    satisfiesDLSafeRule realBuiltinSem N (joined i₁ i₂) r := by
  classical
  simp only [ruleApart, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hr
  obtain ⟨⟨hb, hh⟩, hd⟩ := hr
  intro σI σD hN hbody
  have memI : ∀ a, a ∈ r.body ∨ a ∈ r.head → ∀ v ∈ a.iVars, v ∈ r.iVars := by
    intro a ha v hv
    simp only [SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars, mem_dedup, List.mem_append,
      List.mem_flatMap]
    exact ha.imp (fun h => ⟨a, h, hv⟩) fun h => ⟨a, h, hv⟩
  have memD : ∀ a, a ∈ r.body ∨ a ∈ r.head → ∀ v ∈ a.dVars, v ∈ r.dVars := by
    intro a ha v hv
    simp only [SWRLRule.dVars, SWRLRule.bodyDVars, SWRLRule.headDVars, mem_dedup, List.mem_append,
      List.mem_flatMap]
    exact ha.imp (fun h => ⟨a, h, hv⟩) fun h => ⟨a, h, hv⟩
  have exI : ∀ v, ∃ x : i₁.Object, v ∈ r.iVars → σI v = .inl x := by
    intro v
    by_cases hv : v ∈ r.iVars
    · obtain ⟨a, _, ha⟩ := hN v hv; exact ⟨_, fun _ => ha⟩
    · exact i₁.objectNonempty.elim fun x => ⟨x, fun h => absurd h hv⟩
  obtain ⟨τI, hτI⟩ := Classical.axiomOfChoice exI
  have exD : ∀ v, ∃ x : i₁.Data, v ∈ r.dVars → σD v = .inl x := by
    intro v
    by_cases hv : v ∈ r.dVars
    · obtain ⟨a, ha, hav⟩ := hd v hv
      split at hav
      · rename_i p b w
        obtain rfl := eq_of_beq hav
        have hp := hb _ ha
        simp only [atomApart, bne_iff_ne] at hp
        have hold := hbody _ ha
        have : ∃ x, evalIArg (joined i₁ i₂) σI b = .inl x := by
          cases b with
          | var u => exact ⟨_, hτI u (memI _ (.inl ha) u List.mem_cons_self)⟩
          | ind a => exact ⟨_, rfl⟩
        obtain ⟨x, hx⟩ := this
        simp only [atomHolds] at hold
        rw [hx] at hold
        obtain ⟨z, _, hz⟩ := (joined_data hp _ _).mp hold
        exact ⟨z, fun _ => hz⟩
      · cases hav
    · exact i₁.dataNonempty.elim fun x => ⟨x, fun h => absurd h hv⟩
  obtain ⟨τD, hτD⟩ := Classical.axiomOfChoice exD
  have key : ∀ a, a ∈ r.body ∨ a ∈ r.head →
      (atomHolds realBuiltinSem (joined i₁ i₂) σI σD a ↔ atomHolds realBuiltinSem i₁ τI τD a) :=
    fun a ha => joined_atom (ha.elim (hb a) (hh a)) (fun v hv => hτI v (memI a ha v hv))
      fun v hv => hτD v (memD a ha v hv)
  intro a ha
  refine (key a (.inr ha)).mpr (h τI τD (fun v hv => ?_) (fun a ha => ?_) a ha)
  · obtain ⟨a, haN, hva⟩ := hN v hv
    exact ⟨a, haN, Sum.inl.inj ((hτI v hv).symm.trans hva)⟩
  · exact (key a (.inl ha)).mp (hbody a ha)

theorem withAnonymous_self (i : Interpretation d) :
    i.withAnonymous (fun doc key => i.individuals (.anonymous doc key)) = i := by
  unfold Interpretation.withAnonymous
  have : (fun a => match a with
      | .named a => i.individuals (.named a)
      | .anonymous doc key => i.individuals (.anonymous doc key)) = i.individuals := by
    funext a; cases a <;> rfl
  cases i
  congr

/-- **What the rules can add is bounded by the individual-free part**: a named subsumption that a
    consistent ontology with DL-safe rules entails is entailed by `beside o` alone. -/
theorem beside_of_entailsWithRules (hT : ∀ t, kT t = true → realDatatypeMap.builtin t ∨ t = literalDatatype)
    (hL : ∀ l, kL l = true → ∃ v, realDatatypeMap.lexicalValue l = some v)
    {N : List IRI} {o : Ontology} {rules : List SWRLRule} {a b : IRI}
    (ho : o.all (axiomApart kT kL) = true) (hr : rules.all (ruleApart kT kL) = true)
    (hs : SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules)
    (he : EntailsWithRules realDatatypeMap realBuiltinSem N o rules
      [.subClassOf (.named a) (.named b)]) :
    Entails realDatatypeMap (beside o) [.subClassOf (.named a) (.named b)] := by
  obtain ⟨i, assign, h1, h1r⟩ := hs
  rintro i₂ ⟨as₂, h2⟩
  refine ⟨as₂, fun q hq => ?_⟩
  rw [List.mem_singleton.mp hq]
  intro x hx
  have hm : modelsWithRules realBuiltinSem N
      (joined (i.withAnonymous assign) (i₂.withAnonymous as₂)) o rules := by
    refine ⟨fun doc key => (joined _ _).individuals (.anonymous doc key), ?_⟩
    rw [withAnonymous_self]
    refine ⟨joined_satisfies hT hL ho h1 h2, fun r hrm => ?_⟩
    exact joined_rule (List.all_eq_true.mp hr r hrm) (h1r r hrm)
  obtain ⟨as, hq⟩ := he _ hm
  exact hq _ (List.mem_singleton_self _) (.inr x) hx

end Rules

/-! ## 6. Clearing individual-defined classes -/

section Clearable

private theorem atLeast_congr {α : Type} {p q : α → Prop} (h : ∀ x, p x ↔ q x) (n : Nat) :
    AtLeast n p ↔ AtLeast n q :=
  ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun x hx => (h x).mp (hp x hx)⟩,
   fun ⟨xs, hl, hn, hq⟩ => ⟨xs, hl, hn, fun x hx => (h x).mpr (hq x hx)⟩⟩

/-- The interpretation `i` with every class in `E` cleared to empty. -/
def clearClasses (E : List IRI) (hE : ∀ c ∈ E, c ≠ thing ∧ c ≠ nothing)
    (i : Interpretation d) : Interpretation d where
  Object := i.Object
  objectNonempty := i.objectNonempty
  Data := i.Data
  dataNonempty := i.dataNonempty
  embedValue := i.embedValue
  embedValue_injective := i.embedValue_injective
  classes c x := c ∉ E ∧ i.classes c x
  objectProperties := i.objectProperties
  dataProperties := i.dataProperties
  individuals := i.individuals
  datatypes := i.datatypes
  literalValue := i.literalValue
  lexicalAgreement := i.lexicalAgreement
  named := i.named
  namedIndividual := i.namedIndividual
  thingExt x := ⟨fun h => (hE thing h).1 rfl, i.thingExt x⟩
  nothingExt x h := i.nothingExt x h.2
  topObjectExt := i.topObjectExt
  bottomObjectExt := i.bottomObjectExt
  topDataExt := i.topDataExt
  bottomDataExt := i.bottomDataExt
  literalDatatypeExt := i.literalDatatypeExt
  datatypeAgreement := i.datatypeAgreement

theorem dataHolds_clearClasses {E : List IRI} (hE : ∀ c ∈ E, c ≠ thing ∧ c ≠ nothing)
    (i : Interpretation d) (t : DataRange) (y : i.Data) :
    dataHolds (clearClasses E hE i) y t ↔ dataHolds i y t := by
  induction t generalizing y with
  | datatype _ => exact Iff.rfl
  | complement _ ih => exact not_congr (ih y)
  | intersection _ _ iha ihb => exact and_congr (iha y) (ihb y)
  | union _ _ iha ihb => exact or_congr (iha y) (ihb y)
  | oneOf _ => exact Iff.rfl
  | restriction _ _ => exact Iff.rfl

theorem rolePath_clearClasses {E : List IRI} (hE : ∀ c ∈ E, c ≠ thing ∧ c ≠ nothing)
    (i : Interpretation d) (rs : List ObjectProperty) (x y : i.Object) :
    rolePath (clearClasses E hE i) rs x y ↔ rolePath i rs x y := by
  induction rs generalizing x with
  | nil => exact Iff.rfl
  | cons r rs ih => exact exists_congr fun z => and_congr_right fun _ => ih z

theorem classHolds_clearClasses {E : List IRI} (hE : ∀ c ∈ E, c ≠ thing ∧ c ≠ nothing)
    (i : Interpretation d) :
    ∀ c, classAvoids E c = true → ∀ x, classHolds (clearClasses E hE i) x c ↔ classHolds i x c := by
  intro c
  induction c with
  | named n =>
    intro h x
    simp [classAvoids] at h
    exact ⟨fun hx => hx.2, fun hx => ⟨h, hx⟩⟩
  | complement c ih =>
    intro h x
    exact not_congr (ih h x)
  | intersection a b iha ihb =>
    intro h x
    simp only [classAvoids, Bool.and_eq_true] at h
    exact and_congr (iha h.1 x) (ihb h.2 x)
  | union a b iha ihb =>
    intro h x
    simp only [classAvoids, Bool.and_eq_true] at h
    exact or_congr (iha h.1 x) (ihb h.2 x)
  | objectSome r c ih =>
    intro h x
    exact exists_congr fun y => and_congr_right fun _ => ih h y
  | objectAll r c ih =>
    intro h x
    exact forall_congr' fun y => imp_congr_right fun _ => ih h y
  | objectMin n r c ih =>
    intro h x
    exact atLeast_congr (fun y => and_congr_right fun _ => ih h y) n
  | objectMax n r c ih =>
    intro h x
    exact not_congr (atLeast_congr (fun y => and_congr_right fun _ => ih h y) (n + 1))
  | objectExact n r c ih =>
    intro h x
    exact and_congr (atLeast_congr (fun y => and_congr_right fun _ => ih h y) n)
      (not_congr (atLeast_congr (fun y => and_congr_right fun _ => ih h y) (n + 1)))
  | dataSome r t =>
    intro _ x
    exact exists_congr fun y => and_congr_right fun _ => dataHolds_clearClasses hE i t y
  | dataAll r t =>
    intro _ x
    exact forall_congr' fun y => imp_congr_right fun _ => dataHolds_clearClasses hE i t y
  | dataMin n r t =>
    intro _ x
    exact atLeast_congr (fun y => and_congr_right fun _ => dataHolds_clearClasses hE i t y) n
  | dataMax n r t =>
    intro _ x
    exact not_congr (atLeast_congr (fun y => and_congr_right fun _ => dataHolds_clearClasses hE i t y) (n + 1))
  | dataExact n r t =>
    intro _ x
    exact and_congr (atLeast_congr (fun y => and_congr_right fun _ => dataHolds_clearClasses hE i t y) n)
      (not_congr (atLeast_congr (fun y => and_congr_right fun _ => dataHolds_clearClasses hE i t y) (n + 1)))
  | oneOf _ | objectValue _ _ | objectSelf _ | dataValue _ _ =>
    intro _ _; exact Iff.rfl

theorem axiomHolds_clearClasses {E : List IRI} (hE : ∀ c ∈ E, c ≠ thing ∧ c ≠ nothing)
    (i : Interpretation d) {ax : Axiom} (ha : axiomAvoids E ax = true) :
    axiomHolds (clearClasses E hE i) ax ↔ axiomHolds i ax := by
  have C := fun {c} h x => classHolds_clearClasses hE i c h x
  cases ax with
  | subClassOf a b =>
    simp only [axiomAvoids, Bool.and_eq_true] at ha
    exact forall_congr' fun x => imp_congr (C ha.1 x) (C ha.2 x)
  | equivalentClasses cs =>
    simp only [axiomAvoids, List.all_eq_true] at ha
    exact forall_congr' fun a => forall_congr' fun hma =>
      forall_congr' fun b => forall_congr' fun hmb =>
      forall_congr' fun x => iff_congr (C (ha a hma) x) (C (ha b hmb) x)
  | disjointClasses cs =>
    simp only [axiomAvoids, List.all_eq_true] at ha
    constructor
    · intro h
      refine h.imp_of_mem fun {a b} hma hmb hab x hx => ?_
      exact hab x ⟨(C (ha a hma) x).mpr hx.1, (C (ha b hmb) x).mpr hx.2⟩
    · intro h
      refine h.imp_of_mem fun {a b} hma hmb hab x hx => ?_
      exact hab x ⟨(C (ha a hma) x).mp hx.1, (C (ha b hmb) x).mp hx.2⟩
  | disjointUnion h cs =>
    simp [axiomAvoids] at ha
    refine and_congr
      (forall_congr' fun x => iff_congr ⟨fun hx => hx.2, fun hx => ⟨ha.1, hx⟩⟩
        (exists_congr fun c => and_congr_right fun hc => C (ha.2 c hc) x))
      ⟨fun hp => hp.imp_of_mem fun {a b} hma hmb hab x hx =>
          hab x ⟨(C (ha.2 a hma) x).mpr hx.1, (C (ha.2 b hmb) x).mpr hx.2⟩,
       fun hp => hp.imp_of_mem fun {a b} hma hmb hab x hx =>
          hab x ⟨(C (ha.2 a hma) x).mp hx.1, (C (ha.2 b hmb) x).mp hx.2⟩⟩
  | subObjectPropertyChain rs s =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (rolePath_clearClasses hE i rs x y) Iff.rfl
  | objectPropertyDomain r c =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => C ha x
  | objectPropertyRange r c =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => C ha y
  | dataPropertyDomain r c =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => C ha x
  | dataPropertyRange r t =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
      dataHolds_clearClasses hE i t y
  | datatypeDefinition r t =>
    exact forall_congr' fun y => iff_congr Iff.rfl (dataHolds_clearClasses hE i t y)
  | hasKey c rs ds =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (C ha x) (imp_congr (C ha y) Iff.rfl)
  | classAssertion c a => exact C ha _
  | _ => exact Iff.rfl

theorem clearClasses_axiom_beside {E : List IRI} (hE : ∀ c ∈ E, c ≠ thing ∧ c ≠ nothing)
    (i : Interpretation d) {ax b : Axiom} (hc : axiomClearable E ax = true)
    (hax : axiomHolds i ax) (hb : besideAxiom ax = some b) :
    axiomHolds (clearClasses E hE i) b := by
  unfold axiomClearable at hc
  rw [hb] at hc
  have hsame : (b == ax && axiomAvoids E ax) = true → axiomHolds (clearClasses E hE i) b := by
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1]
    exact (axiomHolds_clearClasses hE i h.2).mpr hax
  cases b with
  | subClassOf s t =>
    cases s with
    | named c =>
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
      rcases hc with hmem | hs
      · exact fun x hx => absurd hmem hx.1
      · exact hsame hs
    | _ => exact hsame hc
  | equivalentClasses cs =>
    simp only [Bool.or_eq_true] at hc
    rcases hc with hcl | hs
    · simp only [Bool.and_eq_true, List.all_eq_true] at hcl
      have hempty : ∀ c ∈ cs, ∀ x, ¬ classHolds (clearClasses E hE i) x c := by
        intro c hcm x hx
        have hc' := hcl.2 c hcm
        rw [Bool.or_eq_true, beq_iff_eq] at hc'
        rcases hc' with rfl | hnm
        · exact (clearClasses E hE i).nothingExt x hx
        · cases c with
          | named n => exact hx.1 (List.contains_iff_mem.mp hnm)
          | _ => cases hnm
      intro a hma b hmb x
      exact ⟨fun h => (hempty a hma x h).elim, fun h => (hempty b hmb x h).elim⟩
    · exact hsame hs
  | _ => exact hsame hc

theorem clearClasses_withAnonymous {E : List IRI} (hE : ∀ c ∈ E, c ≠ thing ∧ c ≠ nothing)
    (i : Interpretation d) (as : String → String → i.Object) :
    (clearClasses E hE i).withAnonymous as = clearClasses E hE (i.withAnonymous as) := rfl

/-- When `besideClearable? o = some E`, clearing every class of `E` turns a model of `o` into a
    model of `beside o`, so any named subsumption `a ⊑ b` with `a ∉ E` entailed by `beside o` is
    already entailed by `o`. -/
theorem entails_of_beside_clearable {o : Ontology} {E : List IRI} {a b : IRI}
    (hcl : besideClearable? o = some E) (ha : a ∉ E)
    (he : Entails d (beside o) [.subClassOf (.named a) (.named b)]) :
    Entails d o [.subClassOf (.named a) (.named b)] := by
  unfold besideClearable? at hcl
  dsimp only at hcl
  generalize hEdef : ((o.filterMap fun ax =>
    match besideAxiom ax with
    | some (.equivalentClasses cs) =>
      if besideAxiom ax == some ax then none
      else if cs.any (· == .named nothing) then
        some (cs.filterMap fun
          | .named n => if n != thing && n != nothing then some n else none
          | _ => none)
      else none
    | _ => none).flatten).eraseDups = E0 at hcl
  split at hcl
  · cases hcl
  split at hcl
  · rename_i hok
    obtain rfl : E0 = E := Option.some.inj hcl
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hok
    obtain ⟨hE, haxAll⟩ := hok
    intro i ⟨as, hs⟩
    have hmod : models (clearClasses E0 hE (i.withAnonymous as)) (beside o) := by
      refine ⟨fun doc key => (i.withAnonymous as).individuals (.anonymous doc key), ?_⟩
      rw [clearClasses_withAnonymous, withAnonymous_self]
      intro b' hb'
      obtain ⟨ax, hax, hbes⟩ := List.mem_filterMap.mp hb'
      exact clearClasses_axiom_beside hE (i.withAnonymous as) (haxAll ax hax) (hs ax hax) hbes
    obtain ⟨as', hq⟩ := he _ hmod
    refine ⟨as, fun q hqm => ?_⟩
    rw [List.mem_singleton.mp hqm]
    intro x hx
    have hx' := hq _ (List.mem_singleton_self _) x ⟨ha, hx⟩
    exact hx'.2
  · cases hcl

end Clearable

end Sabrina.OWL2.SWRL
