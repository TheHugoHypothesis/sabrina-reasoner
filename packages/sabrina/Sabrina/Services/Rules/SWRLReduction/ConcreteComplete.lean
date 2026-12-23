import Sabrina.Services.Rules.SWRLReduction.ConcreteSound
import Proofs.Calculi.Tableau.SROIQD.Model
import Proofs.Semantics.Rules.SWRL
import Proofs.Semantics.Rules.SWRLBuiltins
import Proofs.Services.Rules.SWRLReduction.ConcreteSound
import Proofs.Services.Rules.SWRLReduction.GroundAndRollup

/-!
# Concrete SWRL grounding: completeness under `concreteDataClosed`

A model `I` of the ontology, the other rules and the grounded axioms becomes a model `J` of the
concretely grounded rules too by dropping, from each data property that a data variable reads from
(or a subproperty of one), the values that are not candidates (`restrictData`). The runtime check
`concreteDataClosed` makes every axiom survive this (`restrict_axiomHolds`): data restrictions on
those properties occur only where fewer values cannot falsify them.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

section Restrict

variable {d : DatatypeMap}

/-- `I` with the data property edges `(p, x, y)` kept only when `keep p y`. -/
def restrictData (I : Interpretation d) (keep : IRI → I.Data → Prop)
    (htop : ∀ y, keep topDataProperty y) : Interpretation d :=
  { I with
    dataProperties := fun p x y => I.dataProperties p x y ∧ keep p y
    topDataExt := fun x y => ⟨I.topDataExt x y, htop y⟩
    bottomDataExt := fun x y h => I.bottomDataExt x y h.1 }

variable (I : Interpretation d) (keep : IRI → I.Data → Prop) (htop : ∀ y, keep topDataProperty y)

theorem restrict_objectHolds (r : ObjectProperty) (x y : I.Object) :
    objectHolds (restrictData I keep htop) r x y ↔ objectHolds I r x y := by
  cases r <;> rfl

theorem restrict_rolePath (rs : List ObjectProperty) (x y : I.Object) :
    rolePath (restrictData I keep htop) rs x y ↔ rolePath I rs x y := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    simp only [rolePath]
    exact exists_congr fun z => and_congr (restrict_objectHolds I keep htop r x z) (ih z)

theorem restrict_dataHolds (y : I.Data) (t : DataRange) :
    dataHolds (restrictData I keep htop) y t ↔ dataHolds I y t := by
  induction t with
  | datatype => rfl
  | complement t ih => simp only [dataHolds]; exact not_congr ih
  | intersection a b iha ihb => simp only [dataHolds]; exact and_congr iha ihb
  | union a b iha ihb => simp only [dataHolds]; exact or_congr iha ihb
  | oneOf => rfl
  | restriction => rfl

/-- Implication in the direction a polarity gives: `a → b` at `true`, `b → a` at `false`. -/
def PolImp : Bool → Prop → Prop → Prop
  | true, a, b => a → b
  | false, a, b => b → a

theorem PolImp.of_iff {pos : Bool} {a b : Prop} (h : a ↔ b) : PolImp pos a b := by
  cases pos
  · exact h.mpr
  · exact h.mp

theorem atLeast_mono' {α : Type} {n : Nat} {p q : α → Prop} (h : ∀ x, p x → q x)
    (hp : AtLeast n p) : AtLeast n q := by
  obtain ⟨xs, hl, hn, hx⟩ := hp
  exact ⟨xs, hl, hn, fun x hm => h x (hx x hm)⟩

theorem atLeast_congr' {α : Type} {n : Nat} {p q : α → Prop} (h : ∀ x, p x ↔ q x) :
    AtLeast n p ↔ AtLeast n q :=
  ⟨atLeast_mono' fun x => (h x).mp, atLeast_mono' fun x => (h x).mpr⟩

theorem PolImp.atLeast {pos : Bool} {n : Nat} {α : Type} {p q : α → Prop}
    (h : ∀ x, PolImp pos (p x) (q x)) : PolImp pos (AtLeast n p) (AtLeast n q) := by
  cases pos
  · exact atLeast_mono' h
  · exact atLeast_mono' h

/-- The `DataHasValue` pairs of a class expression. -/
def classDataValues : ClassExpr → List (IRI × Literal)
  | .complement c => classDataValues c
  | .intersection a b | .union a b => classDataValues a ++ classDataValues b
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c
  | .objectMax _ _ c | .objectExact _ _ c => classDataValues c
  | .dataValue p l => [(p, l)]
  | _ => []

variable (P : List IRI)

theorem restrict_data_iff (hP : ∀ p, P.contains p = false → ∀ y, keep p y) {p : IRI}
    (hp : P.contains p = false) (x : I.Object) (y : I.Data) :
    (restrictData I keep htop).dataProperties p x y ↔ I.dataProperties p x y :=
  ⟨And.left, fun h => ⟨h, hP p hp y⟩⟩

/-- **Restriction and polarity**: where `c` cannot force an unasserted value of `P`, it survives
    the restriction in the direction its polarity gives. -/
theorem restrict_classHolds (hP : ∀ p, P.contains p = false → ∀ y, keep p y) :
    ∀ (c : ClassExpr), (∀ q ∈ classDataValues c, P.contains q.1 = true →
      q.1 ≠ bottomDataProperty → keep q.1 (I.literalValue q.2)) →
    ∀ (pos : Bool), dataOpenIn P pos c = false → ∀ x,
      PolImp pos (classHolds I x c) (classHolds (restrictData I keep htop) x c)
  | .named _, _, _, _, _ => PolImp.of_iff Iff.rfl
  | .oneOf _, _, _, _, _ => PolImp.of_iff Iff.rfl
  | .objectValue r a, _, _, _, x => PolImp.of_iff (restrict_objectHolds I keep htop r x _).symm
  | .objectSelf r, _, _, _, x => PolImp.of_iff (restrict_objectHolds I keep htop r x x).symm
  | .complement c, hv, pos, ho, x => by
    have ih := restrict_classHolds hP c hv (!pos) (by simpa [dataOpenIn] using ho) x
    cases pos
    · exact fun h hn => h (ih hn)
    · exact fun h hn => h (ih hn)
  | .intersection a b, hv, pos, ho, x => by
    simp only [dataOpenIn, Bool.or_eq_false_iff] at ho
    have iha := restrict_classHolds hP a (fun q hq => hv q (by simp [classDataValues, hq])) pos ho.1 x
    have ihb := restrict_classHolds hP b (fun q hq => hv q (by simp [classDataValues, hq])) pos ho.2 x
    cases pos
    · exact fun h => ⟨iha h.1, ihb h.2⟩
    · exact fun h => ⟨iha h.1, ihb h.2⟩
  | .union a b, hv, pos, ho, x => by
    simp only [dataOpenIn, Bool.or_eq_false_iff] at ho
    have iha := restrict_classHolds hP a (fun q hq => hv q (by simp [classDataValues, hq])) pos ho.1 x
    have ihb := restrict_classHolds hP b (fun q hq => hv q (by simp [classDataValues, hq])) pos ho.2 x
    cases pos
    · exact fun h => h.elim (fun h => Or.inl (iha h)) (fun h => Or.inr (ihb h))
    · exact fun h => h.elim (fun h => Or.inl (iha h)) (fun h => Or.inr (ihb h))
  | .objectSome r c, hv, pos, ho, x => by
    have ih := fun y => restrict_classHolds hP c hv pos (by simpa [dataOpenIn] using ho) y
    cases pos
    · exact fun ⟨y, hr, hc⟩ => ⟨y, (restrict_objectHolds I keep htop r x y).mp hr, ih y hc⟩
    · exact fun ⟨y, hr, hc⟩ => ⟨y, (restrict_objectHolds I keep htop r x y).mpr hr, ih y hc⟩
  | .objectAll r c, hv, pos, ho, x => by
    have ih := fun y => restrict_classHolds hP c hv pos (by simpa [dataOpenIn] using ho) y
    cases pos
    · exact fun h y hr => ih y (h y ((restrict_objectHolds I keep htop r x y).mpr hr))
    · exact fun h y hr => ih y (h y ((restrict_objectHolds I keep htop r x y).mp hr))
  | .objectMin n r c, hv, pos, ho, x => by
    have ih := fun y => restrict_classHolds hP c hv pos (by simpa [dataOpenIn] using ho) y
    apply PolImp.atLeast
    intro y
    cases pos
    · exact fun ⟨hr, hc⟩ => ⟨(restrict_objectHolds I keep htop r x y).mp hr, ih y hc⟩
    · exact fun ⟨hr, hc⟩ => ⟨(restrict_objectHolds I keep htop r x y).mpr hr, ih y hc⟩
  | .objectMax n r c, hv, pos, ho, x => by
    have ih := fun y => restrict_classHolds hP c hv (!pos) (by simpa [dataOpenIn] using ho) y
    have hm : PolImp (!pos) (AtLeast (n + 1) fun y => objectHolds I r x y ∧ classHolds I y c)
        (AtLeast (n + 1) fun y => objectHolds (restrictData I keep htop) r x y ∧
          classHolds (restrictData I keep htop) y c) := by
      apply PolImp.atLeast
      intro y
      cases pos
      · exact fun ⟨hr, hc⟩ => ⟨(restrict_objectHolds I keep htop r x y).mpr hr, ih y hc⟩
      · exact fun ⟨hr, hc⟩ => ⟨(restrict_objectHolds I keep htop r x y).mp hr, ih y hc⟩
    cases pos
    · exact fun h hn => h (hm hn)
    · exact fun h hn => h (hm hn)
  | .objectExact n r c, hv, pos, ho, x => by
    simp only [dataOpenIn, Bool.or_eq_false_iff] at ho
    have hiff : ∀ y, (objectHolds I r x y ∧ classHolds I y c) ↔
        (objectHolds (restrictData I keep htop) r x y ∧ classHolds (restrictData I keep htop) y c) :=
      fun y => and_congr (restrict_objectHolds I keep htop r x y).symm
        ⟨restrict_classHolds hP c hv true ho.1 y, restrict_classHolds hP c hv false ho.2 y⟩
    exact PolImp.of_iff (and_congr (atLeast_congr' hiff) (not_congr (atLeast_congr' hiff)))
  | .dataSome p t, _, pos, ho, x => by
    cases hp : P.contains p
    · exact PolImp.of_iff (exists_congr fun y => and_congr
        (restrict_data_iff I keep htop P hP hp x y).symm (restrict_dataHolds I keep htop y t).symm)
    · cases pos
      · exact fun ⟨y, hr, ht⟩ => ⟨y, hr.1, (restrict_dataHolds I keep htop y t).mp ht⟩
      · simp [dataOpenIn] at ho; exact absurd (List.contains_iff_mem.mp hp) ho
  | .dataAll p t, _, pos, ho, x => by
    cases hp : P.contains p
    · exact PolImp.of_iff (forall_congr' fun y => imp_congr
        (restrict_data_iff I keep htop P hP hp x y).symm (restrict_dataHolds I keep htop y t).symm)
    · cases pos
      · simp [dataOpenIn] at ho; exact absurd (List.contains_iff_mem.mp hp) ho
      · exact fun h y hr => (restrict_dataHolds I keep htop y t).mpr (h y hr.1)
  | .dataValue p l, hv, pos, _, x => by
    cases pos
    · exact And.left
    · intro h
      refine ⟨h, ?_⟩
      cases hp : P.contains p
      · exact hP p hp _
      · by_cases hb : p = bottomDataProperty
        · subst hb; exact absurd h (I.bottomDataExt _ _)
        · exact hv (p, l) (by simp [classDataValues]) hp hb
  | .dataMin n p t, _, pos, ho, x => by
    cases hp : P.contains p
    · exact PolImp.of_iff (atLeast_congr' fun y => and_congr
        (restrict_data_iff I keep htop P hP hp x y).symm (restrict_dataHolds I keep htop y t).symm)
    · cases pos
      · exact atLeast_mono' fun y ⟨hr, ht⟩ => ⟨hr.1, (restrict_dataHolds I keep htop y t).mp ht⟩
      · simp [dataOpenIn] at ho; exact absurd (List.contains_iff_mem.mp hp) ho
  | .dataMax n p t, _, pos, ho, x => by
    cases hp : P.contains p
    · exact PolImp.of_iff (not_congr (atLeast_congr' fun y => and_congr
        (restrict_data_iff I keep htop P hP hp x y).symm (restrict_dataHolds I keep htop y t).symm))
    · cases pos
      · simp [dataOpenIn] at ho; exact absurd (List.contains_iff_mem.mp hp) ho
      · exact fun h hn => h (atLeast_mono' (fun y ⟨hr, ht⟩ =>
          ⟨hr.1, (restrict_dataHolds I keep htop y t).mp ht⟩) hn)
  | .dataExact n p t, _, pos, ho, x => by
    cases hp : P.contains p
    · have hiff : ∀ y, (I.dataProperties p x y ∧ dataHolds I y t) ↔
          ((restrictData I keep htop).dataProperties p x y ∧
            dataHolds (restrictData I keep htop) y t) := fun y => and_congr
        (restrict_data_iff I keep htop P hP hp x y).symm (restrict_dataHolds I keep htop y t).symm
      exact PolImp.of_iff (and_congr (atLeast_congr' hiff) (not_congr (atLeast_congr' hiff)))
    · simp [dataOpenIn] at ho; exact absurd (List.contains_iff_mem.mp hp) ho

end Restrict

/-! ## 2. Axioms -/

/-- The `DataHasValue` and data assertion pairs of an axiom. -/
def axiomDataValues : Axiom → List (IRI × Literal)
  | .subClassOf a b => classDataValues a ++ classDataValues b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap classDataValues
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .hasKey c _ _ | .classAssertion c _ => classDataValues c
  | .dataAssertion p _ l => [(p, l)]
  | _ => []

/-- The data property inclusions an axiom states (as in `dataPropertyClosure`). -/
def axiomDataEdges : Axiom → List (IRI × IRI)
  | .subDataProperty p q => [(p, q)]
  | .equivalentDataProperties ps => ps.flatMap fun p => ps.map (p, ·)
  | _ => []

section RestrictAxiom

variable {d : DatatypeMap}
variable (I : Interpretation d) (keep : IRI → I.Data → Prop) (htop : ∀ y, keep topDataProperty y)
variable (P : List IRI) (hP : ∀ p, P.contains p = false → ∀ y, keep p y)

include hP in
theorem restrict_classIff {c : ClassExpr}
    (hv : ∀ q ∈ classDataValues c, P.contains q.1 = true → q.1 ≠ bottomDataProperty →
      keep q.1 (I.literalValue q.2))
    (hb : dataOpenBoth P c = false) (x : I.Object) :
    classHolds I x c ↔ classHolds (restrictData I keep htop) x c := by
  simp only [dataOpenBoth, Bool.or_eq_false_iff] at hb
  exact ⟨restrict_classHolds I keep htop P hP c hv true hb.1 x,
    restrict_classHolds I keep htop P hP c hv false hb.2 x⟩

include hP in
/-- **Axioms survive the restriction** when they cannot force an unasserted value of `P`, their
    asserted values are kept, and `keep` follows their data property inclusions. -/
theorem restrict_axiomHolds (a : Axiom) (ho : axiomDataOpen P a = false)
    (hv : ∀ q ∈ axiomDataValues a, P.contains q.1 = true → q.1 ≠ bottomDataProperty →
      keep q.1 (I.literalValue q.2))
    (hedge : ∀ r s, (r, s) ∈ axiomDataEdges a → ∀ y, keep r y → keep s y)
    (h : axiomHolds I a) : axiomHolds (restrictData I keep htop) a := by
  have pos := restrict_classHolds I keep htop P hP
  have iff := fun {c} hv hb x => restrict_classIff I keep htop P hP (c := c) hv hb x
  cases a with
  | subClassOf a b =>
    simp only [axiomDataOpen, Bool.or_eq_false_iff] at ho
    have hva := fun q hq => hv q (List.mem_append_left _ hq)
    have hvb := fun q hq => hv q (List.mem_append_right _ hq)
    exact fun x hx => pos b hvb true ho.2 x (h x (pos a hva false ho.1 x hx))
  | equivalentClasses cs =>
    simp only [axiomDataOpen, List.any_eq_false] at ho
    have hc := fun c (hc : c ∈ cs) =>
      iff (fun q hq => hv q (List.mem_flatMap.mpr ⟨c, hc, hq⟩)) (by simpa using ho c hc)
    exact fun a ha b hb x => ((hc a ha x).symm.trans (h a ha b hb x)).trans (hc b hb x)
  | disjointClasses cs =>
    simp only [axiomDataOpen, List.any_eq_false] at ho
    exact (List.Pairwise.imp_of_mem (fun {a b} ha hb hab x ⟨hxa, hxb⟩ =>
      hab x ⟨pos a (fun q hq => hv q (List.mem_flatMap.mpr ⟨a, ha, hq⟩)) false
          (by simpa using ho a ha) x hxa,
        pos b (fun q hq => hv q (List.mem_flatMap.mpr ⟨b, hb, hq⟩)) false
          (by simpa using ho b hb) x hxb⟩) h)
  | disjointUnion c cs =>
    simp only [axiomDataOpen, List.any_eq_false] at ho
    have hc := fun c (hc : c ∈ cs) =>
      iff (fun q hq => hv q (List.mem_flatMap.mpr ⟨c, hc, hq⟩)) (by simpa using ho c hc)
    refine ⟨fun x => (h.1 x).trans ⟨fun ⟨c, hm, hx⟩ => ⟨c, hm, (hc c hm x).mp hx⟩,
      fun ⟨c, hm, hx⟩ => ⟨c, hm, (hc c hm x).mpr hx⟩⟩, ?_⟩
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab x ⟨hxa, hxb⟩ =>
      hab x ⟨(hc a ha x).mpr hxa, (hc b hb x).mpr hxb⟩) h.2
  | objectPropertyDomain r c =>
    simp only [axiomDataOpen] at ho
    exact fun x y hr => pos c hv true ho x (h x y ((restrict_objectHolds I keep htop r x y).mp hr))
  | objectPropertyRange r c =>
    simp only [axiomDataOpen] at ho
    exact fun x y hr => pos c hv true ho y (h x y ((restrict_objectHolds I keep htop r x y).mp hr))
  | dataPropertyDomain r c =>
    simp only [axiomDataOpen] at ho
    exact fun x y hr => pos c hv true ho x (h x y hr.1)
  | classAssertion c a =>
    simp only [axiomDataOpen] at ho
    exact pos c hv true ho _ h
  | hasKey c rs ds =>
    simp only [axiomDataOpen, Bool.or_eq_false_iff] at ho
    intro x y hx hy hnx hny hrs hds
    exact h x y ((iff hv ho.2 x).mpr hx) ((iff hv ho.2 y).mpr hy) hnx hny
      (fun r hr => let ⟨z, hz, h1, h2⟩ := hrs r hr
        ⟨z, hz, (restrict_objectHolds I keep htop r x z).mp h1,
          (restrict_objectHolds I keep htop r y z).mp h2⟩)
      (fun r hr => let ⟨z, h1, h2⟩ := hds r hr; ⟨z, h1.1, h2.1⟩)
  | subDataProperty r s =>
    exact fun x y hr => ⟨h x y hr.1, hedge r s (by simp [axiomDataEdges]) y hr.2⟩
  | equivalentDataProperties rs =>
    exact fun r hr s hs x y => ⟨fun h1 => ⟨(h r hr s hs x y).mp h1.1,
        hedge r s (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨s, hs, rfl⟩⟩) y h1.2⟩,
      fun h1 => ⟨(h r hr s hs x y).mpr h1.1,
        hedge s r (List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨r, hr, rfl⟩⟩) y h1.2⟩⟩
  | disjointDataProperties rs =>
    exact List.Pairwise.imp (fun hab x y ⟨h1, h2⟩ => hab x y ⟨h1.1, h2.1⟩) h
  | dataPropertyRange r t =>
    exact fun x y hr => (restrict_dataHolds I keep htop y t).mpr (h x y hr.1)
  | functionalDataProperty r => exact fun x y z h1 h2 => h x y z h1.1 h2.1
  | datatypeDefinition r t => exact fun y => (h y).trans (restrict_dataHolds I keep htop y t).symm
  | dataAssertion r a l =>
    refine ⟨h, ?_⟩
    cases hp : P.contains r
    · exact hP r hp _
    · by_cases hb : r = bottomDataProperty
      · subst hb; exact absurd h (I.bottomDataExt _ _)
      · exact hv (r, l) (by simp [axiomDataValues]) hp hb
  | negativeDataAssertion r a l => exact fun h1 => h h1.1
  | subObjectPropertyChain rs s =>
    exact fun x y hp => (restrict_objectHolds I keep htop s x y).mpr
      (h x y ((restrict_rolePath I keep htop rs x y).mp hp))
  | _ =>
    simp only [axiomHolds, restrict_objectHolds] at h ⊢
    exact h

end RestrictAxiom

/-! ## 3. Rule atoms -/

theorem classDataValues_of_dataValueOn {P : List IRI} :
    ∀ {c : ClassExpr}, dataValueOn P c = false → ∀ q ∈ classDataValues c, P.contains q.1 = false
  | .complement c, h, q, hq => classDataValues_of_dataValueOn (c := c) h q hq
  | .intersection a b, h, q, hq | .union a b, h, q, hq => by
    simp only [dataValueOn, Bool.or_eq_false_iff] at h
    rcases List.mem_append.mp hq with hq | hq
    · exact classDataValues_of_dataValueOn h.1 q hq
    · exact classDataValues_of_dataValueOn h.2 q hq
  | .objectSome _ c, h, q, hq | .objectAll _ c, h, q, hq | .objectMin _ _ c, h, q, hq
  | .objectMax _ _ c, h, q, hq | .objectExact _ _ c, h, q, hq =>
    classDataValues_of_dataValueOn (c := c) h q hq
  | .dataValue p l, h, q, hq => by
    simp only [classDataValues, List.mem_singleton] at hq
    subst hq; exact h
  | .named _, _, q, hq | .oneOf _, _, q, hq | .objectValue _ _, _, q, hq
  | .objectSelf _, _, q, hq | .dataSome _ _, _, q, hq | .dataAll _ _, _, q, hq
  | .dataMin _ _ _, _, q, hq | .dataMax _ _ _, _, q, hq | .dataExact _ _ _, _, q, hq => by
    simp [classDataValues] at hq

section RestrictAtom

variable (I : Interpretation realDatatypeMap) (keep : IRI → I.Data → Prop)
variable (htop : ∀ y, keep topDataProperty y)
variable (P : List IRI) (hP : ∀ p, P.contains p = false → ∀ y, keep p y)

/-- The built-ins see only data values, which the restriction keeps. -/
theorem restrict_realBuiltinSem (b : IRI) (xs : List I.Data) :
    realBuiltinSem (restrictData I keep htop) b xs ↔ realBuiltinSem I b xs := by
  unfold realBuiltinSem
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩ <;> exact Iff.rfl

theorem restrict_evalDArg (σD : IRI → I.Data) (a : DArg) :
    evalDArg (restrictData I keep htop) σD a = evalDArg I σD a := by
  cases a <;> rfl

theorem restrict_builtin (σD : IRI → I.Data) (b : IRI) (args : List DArg) :
    realBuiltinSem (restrictData I keep htop) b (args.map (evalDArg (restrictData I keep htop) σD)) ↔
      realBuiltinSem I b (args.map (evalDArg I σD)) := by
  have : args.map (evalDArg (restrictData I keep htop) σD) = args.map (evalDArg I σD) :=
    List.map_congr_left fun a _ => restrict_evalDArg I keep htop σD a
  rw [this]
  exact restrict_realBuiltinSem I keep htop b _

/-- A class atom the restriction preserves at the given polarity. -/
def ClassAtomOK (P : List IRI) (pos : Bool) : SWRLAtom → Prop
  | .classAtom c _ => dataOpenIn P pos c = false ∧ dataValueOn P c = false
  | _ => True

theorem classAtomOK_subst {P : List IRI} {pos : Bool} {a : SWRLAtom}
    (envI : List (IRI × Individual)) (envD : List (IRI × Literal)) (h : ClassAtomOK P pos a) :
    ClassAtomOK P pos (a.subst envI envD) := by
  cases a <;> first | exact h | trivial

include hP in
/-- A body atom true after the restriction was true before it. -/
theorem restrict_atom_down {a : SWRLAtom} (ha : ClassAtomOK P false a) (σI : IRI → I.Object)
    (σD : IRI → I.Data)
    (h : atomHolds realBuiltinSem (restrictData I keep htop) σI σD a) :
    atomHolds realBuiltinSem I σI σD a := by
  cases a with
  | classAtom c x =>
    obtain ⟨ho, hv⟩ := ha
    exact restrict_classHolds I keep htop P hP c
      (fun q hq hc _ => by rw [classDataValues_of_dataValueOn hv q hq] at hc; cases hc) false ho _ h
  | dataRangeAtom t y => exact (restrict_dataHolds I keep htop _ t).mp h
  | objectPropertyAtom r x y => exact (restrict_objectHolds I keep htop r _ _).mp h
  | dataPropertyAtom p x y => exact h.1
  | sameIndividualAtom => exact h
  | differentIndividualsAtom => exact h
  | builtinAtom b args => exact (restrict_builtin I keep htop σD b args).mp h

include hP in
/-- A head atom true before the restriction stays true when its data value is kept. -/
theorem restrict_atom_up {a : SWRLAtom} (ha : ClassAtomOK P true a) (σI : IRI → I.Object)
    (σD : IRI → I.Data)
    (hd : ∀ p x y, a = .dataPropertyAtom p x y → keep p (evalDArg I σD y))
    (h : atomHolds realBuiltinSem I σI σD a) :
    atomHolds realBuiltinSem (restrictData I keep htop) σI σD a := by
  cases a with
  | classAtom c x =>
    obtain ⟨ho, hv⟩ := ha
    exact restrict_classHolds I keep htop P hP c
      (fun q hq hc _ => by rw [classDataValues_of_dataValueOn hv q hq] at hc; cases hc) true ho _ h
  | dataRangeAtom t y => exact (restrict_dataHolds I keep htop _ t).mpr h
  | objectPropertyAtom r x y => exact (restrict_objectHolds I keep htop r _ _).mpr h
  | dataPropertyAtom p x y => exact ⟨h, hd p x y rfl⟩
  | sameIndividualAtom => exact h
  | differentIndividualsAtom => exact h
  | builtinAtom b args => exact (restrict_builtin I keep htop σD b args).mpr h

end RestrictAtom

section PropComplete

variable {I : Interpretation realDatatypeMap}

/-- The binding agrees with the data assignment. -/
def EnvAgree (I : Interpretation realDatatypeMap) (env : List (IRI × Literal))
    (σD : IRI → I.Data) : Prop :=
  ∀ v l, env.lookup v = some l → σD v = I.literalValue l

theorem applyEnvD_agree {env : List (IRI × Literal)} {σD : IRI → I.Data}
    (h : EnvAgree I env σD) : applyEnvD I env σD = σD := by
  funext v
  cases hv : env.lookup v with
  | none => simp [applyEnvD, hv]
  | some l => rw [applyEnvD_of_lookup hv, h v l hv]

theorem EnvAgree.cons {env : List (IRI × Literal)} {σD : IRI → I.Data} {w : IRI} {l : Literal}
    (h : EnvAgree I env σD) (hw : σD w = I.literalValue l) : EnvAgree I ((w, l) :: env) σD := by
  intro v l' hv
  by_cases hvw : v = w
  · subst hvw
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hv
    subst hv; exact hw
  · simp only [List.lookup, beq_false_of_ne hvw] at hv
    exact h v l' hv

/-- A true atom is not refuted, and an output it binds has its value. -/
theorem propAtom_complete {env : List (IRI × Literal)} {a : SWRLAtom} {out : PropOut}
    {σI : IRI → I.Object} {σD : IRI → I.Data}
    (hok : AtomOK a) (he : EnvOwl env) (hag : EnvAgree I env σD)
    (hh : atomHolds realBuiltinSem I σI σD a) (h : propAtom env a = .ok out) :
    out ≠ .refuted ∧ ∀ w l, out = .drop (some (w, l)) → σD w = I.literalValue l := by
  have hσ := applyEnvD_agree hag
  cases a with
  | builtinAtom b args =>
    obtain ⟨htemp, hlits⟩ := hok
    simp only [propAtom] at h
    split at h
    · cases h; exact ⟨nofun, nofun⟩
    split at h
    · rename_i vals hvals
      split at h
      · cases h
      split at h
      · cases h; exact ⟨nofun, nofun⟩
      · rename_i hrel
        exfalso
        obtain ⟨vs, rfl, hvt, hvs⟩ := mapM_evalDArgWithEnv_owl (I := I) he hlits hvals
        rw [evalConcreteBuiltinRel_owl htemp] at hrel
        have hargs := hvs env (EnvExt.refl _) σD
        rw [hσ] at hargs
        simp only [atomHolds, hargs] at hh
        exact hrel ((realBuiltinSem_values_iff I b vs hvt).mp hh)
    · split at h
      · rename_i outVar inArgs _
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          have hfun' : isFunctionalBuiltin b = true := by
            simp only [isConcreteFunctionalBuiltin, Bool.or_eq_true, htemp] at hcond
            simpa using hcond.1
          split at h
          · rename_i inVals hin
            obtain ⟨ins, rfl, hint, hins⟩ := mapM_evalDArgWithEnv_owl (I := I) he
              (fun l hl => hlits l (List.mem_cons_of_mem _ hl)) hin
            have hins' := hins env (EnvExt.refl _) σD
            rw [hσ] at hins'
            simp only [atomHolds, List.map_cons, evalDArg, hins'] at hh
            obtain ⟨out', hout', hz⟩ := realBuiltinSem_functional_output I hfun' _ ins hint hh
            have heng : evalConcreteBuiltinOutput? b (ins.map .owl) = some (.owl out') := by
              rw [evalConcreteBuiltinOutput_owl htemp, hout']; rfl
            split at h
            · rename_i outVal hout
              rw [heng] at hout; cases hout
              split at h
              · rename_i outLit hlit
                split at h
                · rename_i hdec
                  cases h
                  have hdec' : decodeBuiltinLiteral? outLit = some (.owl out') := by
                    simpa using hdec
                  refine ⟨nofun, fun w l hwl => ?_⟩
                  cases hwl
                  rw [hz, (litOwl_value (I := I) hdec').1]
                · cases h; exact ⟨nofun, nofun⟩
              · cases h; exact ⟨nofun, nofun⟩
            · rename_i hout
              rw [heng] at hout; cases hout
          · cases h; exact ⟨nofun, nofun⟩
        · cases h; exact ⟨nofun, nofun⟩
      · cases h; exact ⟨nofun, nofun⟩
  | dataRangeAtom => exact absurd hok id
  | classAtom => simp only [propAtom] at h; cases h; exact ⟨nofun, nofun⟩
  | objectPropertyAtom => simp only [propAtom] at h; cases h; exact ⟨nofun, nofun⟩
  | dataPropertyAtom => simp only [propAtom] at h; cases h; exact ⟨nofun, nofun⟩
  | sameIndividualAtom => simp only [propAtom] at h; cases h; exact ⟨nofun, nofun⟩
  | differentIndividualsAtom => simp only [propAtom] at h; cases h; exact ⟨nofun, nofun⟩

theorem propPass_complete {σI : IRI → I.Object} {σD : IRI → I.Data} {body : List SWRLAtom} :
    ∀ {env : List (IRI × Literal)} {ch : Bool} {kept : List SWRLAtom} {res},
    (∀ a ∈ body, AtomOK a ∧ atomHolds realBuiltinSem I σI σD a) → EnvOwl env →
    EnvAgree I env σD → propPass env ch kept body = .ok res →
    ∃ env' ch' kept', res = some (env', ch', kept') ∧ EnvAgree I env' σD := by
  induction body with
  | nil =>
    intro env ch kept res _ _ hag h
    simp only [propPass, Except.ok.injEq] at h
    exact ⟨_, _, _, h.symm, hag⟩
  | cons a rest ih =>
    intro env ch kept res hb he hag h
    have hbr := fun b (hb' : b ∈ rest) => hb b (List.mem_cons_of_mem _ hb')
    obtain ⟨hoka, hha⟩ := hb a (List.mem_cons_self ..)
    simp only [propPass, bind, Except.bind] at h
    cases hpa : propAtom env a with
    | error e => rw [hpa] at h; cases h
    | ok out =>
      rw [hpa] at h
      obtain ⟨hnr, hbind⟩ := propAtom_complete hoka he hag hha hpa
      cases out with
      | refuted => exact absurd rfl hnr
      | keep => exact ih hbr he hag h
      | drop bnd? =>
        cases bnd? with
        | none => exact ih hbr he hag h
        | some wl =>
          obtain ⟨w, l⟩ := wl
          obtain ⟨-, hl, -⟩ := propAtom_drop_sound (I := I) hoka he hpa
          have he1 : EnvOwl ((w, l) :: env) := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hl
            · exact he p hp
          exact ih hbr he1 (hag.cons (hbind w l rfl)) h

theorem propagateBuiltinsAux_complete {σI : IRI → I.Object} {σD : IRI → I.Data} :
    ∀ (fuel : Nat) {env : List (IRI × Literal)} {body : List SWRLAtom} {res},
    (∀ a ∈ body, AtomOK a ∧ atomHolds realBuiltinSem I σI σD a) → EnvOwl env →
    EnvAgree I env σD → propagateBuiltinsAux fuel env body = .ok res →
    ∃ env' rem, res = some (env', rem) ∧ EnvAgree I env' σD
  | 0, env, body, res, _, _, hag, h => by
    simp only [propagateBuiltinsAux, Except.ok.injEq] at h
    exact ⟨_, _, h.symm, hag⟩
  | fuel + 1, env, body, res, hb, he, hag, h => by
    simp only [propagateBuiltinsAux, bind, Except.bind] at h
    cases hp : propPass env false [] body with
    | error e => rw [hp] at h; cases h
    | ok r =>
      rw [hp] at h
      obtain ⟨env1, ch, kept, rfl, hag1⟩ := propPass_complete hb he hag hp
      obtain ⟨-, he1, hk, -, -, -⟩ := propPass_sound (I := I)
        (fun a ha => (hb a ha).1) he hp
      dsimp only at h
      split at h
      · refine propagateBuiltinsAux_complete (σI := σI) fuel (fun a ha => ?_) he1 hag1 h
        rcases hk a (List.mem_reverse.mp ha) with ha | ha
        · cases ha
        · exact hb a ha
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        exact ⟨_, _, h.symm, hag1⟩

end PropComplete

/-! ## 5. One instance and one rule -/

theorem mapM_except_of_mem {α β : Type} {f : α → Except String β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y
  | [], _, _, x, hx => nomatch hx
  | x0 :: xs, ys, h, x, hx => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hx0 : f x0 with
    | error e => rw [hx0] at h; cases h
    | ok y0 =>
      rw [hx0] at h
      cases hxs : xs.mapM f with
      | error e => rw [hxs] at h; cases h
      | ok ys0 =>
        rw [hxs] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨y0, List.mem_cons_self .., hx0⟩
        · obtain ⟨y, hy, hfy⟩ := mapM_except_of_mem hxs x hx
          exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

theorem dVars_nil_of_head {gr : SWRLRule} (h : gr.dVars.isEmpty = true) {a : SWRLAtom}
    (ha : a ∈ gr.head) {v : IRI} (hv : v ∈ a.dVars) : False := by
  have : v ∈ gr.dVars := by
    simp only [SWRLRule.dVars, SWRLRule.headDVars, List.mem_eraseDups, List.mem_append,
      List.mem_flatMap]
    exact .inr ⟨a, ha, hv⟩
  rw [List.isEmpty_iff] at h
  rw [h] at this; cases this

section InstanceComplete

variable (I : Interpretation realDatatypeMap) (keep : IRI → I.Data → Prop)
variable (htop : ∀ y, keep topDataProperty y)
variable (P : List IRI) (hP : ∀ p, P.contains p = false → ∀ y, keep p y)

include hP in
/-- **One ground instance is complete.** If its axioms hold in `I` and the data values its head
    produces are kept, the instance holds in the restriction whenever its binding agrees. -/
theorem groundConcreteInstance_complete {rI : SWRLRule} {envD : List (IRI × Literal)}
    {axs : List Axiom} {hd : DataCandidates}
    (hok : ∀ a ∈ rI.body, AtomOK a) (hcb : ∀ a ∈ rI.body, ClassAtomOK P false a)
    (hch : ∀ a ∈ rI.head, ClassAtomOK P true a) (he : EnvOwl envD)
    (h : groundConcreteInstance true rI envD = .ok (axs, hd)) (hI : satisfies I axs)
    (hkeep : ∀ q ∈ hd, keep q.1 (I.literalValue q.2))
    (σI : IRI → I.Object) (σD : IRI → I.Data) (hag : EnvAgree I envD σD)
    (hbody : ∀ a ∈ rI.body, atomHolds realBuiltinSem (restrictData I keep htop) σI σD a) :
    ∀ a ∈ rI.head, atomHolds realBuiltinSem (restrictData I keep htop) σI σD a := by
  simp only [groundConcreteInstance, bind, Except.bind] at h
  cases hp : propagateBuiltinsAux (rI.body.length + 2) envD rI.body with
  | error e => rw [hp] at h; cases h
  | ok r =>
    rw [hp] at h
    obtain ⟨env, rem, rfl, hag'⟩ := propagateBuiltinsAux_complete (I := restrictData I keep htop)
      (σI := σI) _ (fun a ha => ⟨hok a ha, hbody a ha⟩) he hag hp
    obtain ⟨-, -, hrem, -⟩ := propagateBuiltinsAux_sound (I := I) _ hok he hp
    have hag2 : EnvAgree I env σD := hag'
    dsimp only at h
    split at h
    · cases h
    rename_i hchk1
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at hchk1
    split at h
    · cases h
    simp only [↓reduceIte] at h
    -- the ground rule holds in `I`
    have key : (∀ b ∈ rem.map (SWRLAtom.subst [] env), atomHolds realBuiltinSem I σI σD b) →
        ∀ a ∈ rI.head.map (SWRLAtom.subst [] env), atomHolds realBuiltinSem I σI σD a := by
      have hiff : ∀ (gr : SWRLRule) (axs' : List Axiom),
          (encodeSingleIndGroundRule gr <|> encodeGroundRule gr) = some axs' →
          satisfies I axs' → (∀ b ∈ gr.body, atomHolds realBuiltinSem I σI σD b) →
          ∀ a ∈ gr.head, atomHolds realBuiltinSem I σI σD a := by
        intro gr axs' he' hs
        cases he1 : encodeSingleIndGroundRule gr with
        | some a1 =>
          rw [he1] at he'
          simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at he'
          subst he'
          exact (encodeSingleIndGroundRule_holds_iff realBuiltinSem I σI σD he1).mp hs
        | none =>
          rw [he1] at he'
          simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at he'
          exact (encodeGroundRule_holds_iff realBuiltinSem I σI σD he').mp hs
      split at h
      · rename_i axs' he'
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact hiff _ axs' he' hI
      · cases h
    have hhd : hd = headDataCandidates
        ⟨rem.map (SWRLAtom.subst [] env), rI.head.map (SWRLAtom.subst [] env)⟩ := by
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        exact h.2.symm
      · cases h
    have hσ := applyEnvD_agree hag2
    have hbI : ∀ b ∈ rem.map (SWRLAtom.subst [] env), atomHolds realBuiltinSem I σI σD b := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      rw [atomHolds_subst_iff, applyEnvI_nil, hσ]
      exact restrict_atom_down I keep htop P hP (hcb a (hrem a ha)) σI σD (hbody a (hrem a ha))
    intro a ha
    have hhI := key hbI _ (List.mem_map_of_mem ha)
    rw [atomHolds_subst_iff, applyEnvI_nil, hσ] at hhI
    refine restrict_atom_up I keep htop P hP (hch a ha) σI σD (fun p x y hax => ?_) hhI
    subst hax
    have hmem : SWRLAtom.subst [] env (.dataPropertyAtom p x y) ∈
        rI.head.map (SWRLAtom.subst [] env) := List.mem_map_of_mem ha
    cases y with
    | lit l =>
      have : (p, l) ∈ hd := by
        rw [hhd]
        exact List.mem_filterMap.mpr ⟨_, hmem, by simp [SWRLAtom.subst, DArg.subst]⟩
      exact hkeep _ this
    | var v =>
      cases hv : env.lookup v with
      | none =>
        exfalso
        refine dVars_nil_of_head (gr := ⟨rem.map (SWRLAtom.subst [] env),
          rI.head.map (SWRLAtom.subst [] env)⟩) hchk1.1 hmem (v := v) ?_
        simp [SWRLAtom.subst, DArg.subst, hv, SWRLAtom.dVars, DArg.vars]
      | some l =>
        have : (p, l) ∈ hd := by
          rw [hhd]
          exact List.mem_filterMap.mpr ⟨_, hmem, by simp [SWRLAtom.subst, DArg.subst, hv]⟩
        simp only [evalDArg]
        rw [hag2 v l hv]
        exact hkeep _ this

end InstanceComplete

theorem mem_sourceProperties {r : SWRLRule} {dv q : IRI} (h : q ∈ sourceProperties r dv) :
    ∃ x, SWRLAtom.dataPropertyAtom q x (.var dv) ∈ r.body := by
  simp only [sourceProperties, List.mem_eraseDups, List.mem_filterMap] at h
  obtain ⟨a, ha, hq⟩ := h
  cases a with
  | dataPropertyAtom p x y =>
    cases y with
    | var w =>
      dsimp only at hq
      split at hq
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, -⟩ := hc
        cases hq; exact ⟨x, ha⟩
      · cases hq
    | lit => cases hq
  | _ => cases hq

theorem mem_candidateLits {F : DataCandidates} {r : SWRLRule} {dv p : IRI} {ps : List IRI}
    {l : Literal} {lits : List Literal} (hs : sourceProperties r dv = p :: ps) (hpl : (p, l) ∈ F)
    (hps : ∀ prop ∈ ps, ∃ other, (prop, other) ∈ F ∧ decodeLiteral l = decodeLiteral other)
    (h : candidateLits F r dv = .ok lits) : l ∈ lits := by
  simp only [candidateLits, hs, Except.ok.injEq] at h
  subst h
  refine List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨(p, l), hpl, ?_⟩)
  dsimp only
  have hc : (p == p && ps.all fun prop => F.any fun (target, other) =>
      prop == target && decodeLiteral l == decodeLiteral other) = true := by
    rw [beq_self_eq_true, Bool.true_and, List.all_eq_true]
    intro prop hprop
    obtain ⟨other, hm, hdec⟩ := hps prop hprop
    exact List.any_eq_true.mpr ⟨(prop, other), hm, by simp [hdec]⟩
  rw [if_pos hc]

/-- Binding enumeration misses no choice of candidates. -/
theorem dataEnvs_complete {F : DataCandidates} {r : SWRLRule} (choice : IRI → Literal) :
    ∀ {dvs : List IRI} {envs : List (List (IRI × Literal))} {res},
    dataEnvs F r envs dvs = .ok res →
    (∀ dv ∈ dvs, ∀ lits, candidateLits F r dv = .ok lits → choice dv ∈ lits) →
    ∀ e ∈ envs, ∃ envs', res = some envs' ∧
      ∃ e' ∈ envs', ∀ q ∈ e', q ∈ e ∨ (q.1 ∈ dvs ∧ q.2 = choice q.1)
  | [], envs, res, h, _, e, he => by
    simp only [dataEnvs, Except.ok.injEq] at h
    exact ⟨envs, h.symm, e, he, fun q hq => .inl hq⟩
  | dv :: dvs, envs, res, h, hc, e, he => by
    simp only [dataEnvs, bind, Except.bind] at h
    cases hl : candidateLits F r dv with
    | error err => rw [hl] at h; cases h
    | ok lits =>
      rw [hl] at h
      have hmem := hc dv (List.mem_cons_self ..) lits hl
      dsimp only at h
      split at h
      · rename_i hemp
        rw [List.isEmpty_iff] at hemp
        rw [hemp] at hmem; cases hmem
      obtain ⟨envs', hres, e', he', hq⟩ := dataEnvs_complete choice h
        (fun d hd => hc d (List.mem_cons_of_mem _ hd)) ((dv, choice dv) :: e)
        (List.mem_flatMap.mpr ⟨_, hmem, List.mem_map.mpr ⟨e, he, rfl⟩⟩)
      refine ⟨envs', hres, e', he', fun q hqm => ?_⟩
      rcases hq q hqm with hq | ⟨hq1, hq2⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact .inr ⟨List.mem_cons_self .., rfl⟩
        · exact .inl hq
      · exact .inr ⟨List.mem_cons_of_mem _ hq1, hq2⟩

theorem decodeLiteral_eq_of_value {I : Interpretation realDatatypeMap} {l l' : Literal}
    (hl : (decodeLiteral l).isSome = true) (hl' : (decodeLiteral l').isSome = true)
    (h : I.literalValue l = I.literalValue l') : decodeLiteral l = decodeLiteral l' := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp hl'
  rw [I.lexicalAgreement l _ (realLexical_of_decode ha),
    I.lexicalAgreement l' _ (realLexical_of_decode ha')] at h
  have := Sum.inl.inj (I.embedValue_injective h)
  rw [ha, ha', this]

/-- Every variable `dataEnvs` reached had its candidates computed. -/
theorem dataEnvs_candidate {F : DataCandidates} {r : SWRLRule} :
    ∀ {dvs : List IRI} {envs : List (List (IRI × Literal))} {envs'},
    dataEnvs F r envs dvs = .ok (some envs') → ∀ v ∈ dvs, ∃ lits, candidateLits F r v = .ok lits
  | [], _, _, _, v, hv => nomatch hv
  | dv :: dvs, envs, envs', h, v, hv => by
    simp only [dataEnvs, bind, Except.bind] at h
    cases hl : candidateLits F r dv with
    | error err => rw [hl] at h; cases h
    | ok lits =>
      rw [hl] at h
      dsimp only at h
      split at h
      · cases h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨lits, hl⟩
      · exact dataEnvs_candidate h v hv

section RuleComplete

variable (I : Interpretation realDatatypeMap) (keep : IRI → I.Data → Prop)
variable (htop : ∀ y, keep topDataProperty y)
variable (P : List IRI) (hP : ∀ p, P.contains p = false → ∀ y, keep p y)

include hP in
/-- **One rule is complete.** If the axioms of its grounding on `F` hold in `I`, the values its
    heads produce are kept, and every kept value of a source property is a candidate in `F`, the
    rule holds in the restriction. -/
theorem groundConcreteRule_complete {F : DataCandidates} {namedInds : List IRI} {r : SWRLRule}
    {axs : List Axiom} {outs : DataCandidates}
    (hok : ∀ a ∈ r.body, AtomOK a) (hcb : ∀ a ∈ r.body, ClassAtomOK P false a)
    (hch : ∀ a ∈ r.head, ClassAtomOK P true a)
    (h : groundConcreteRule F namedInds r true = .ok (axs, outs)) (hI : satisfies I axs)
    (hkeep : ∀ q ∈ outs, keep q.1 (I.literalValue q.2))
    (hsrc : ∀ v ∈ r.bodyNonBuiltinDVars, ∀ q ∈ sourceProperties r v, ∀ y, keep q y →
      ∃ l, (q, l) ∈ F ∧ y = I.literalValue l ∧ (decodeLiteral l).isSome = true) :
    satisfiesDLSafeRule realBuiltinSem namedInds (restrictData I keep htop) r := by
  classical
  intro σI σD hbound hbody
  -- the candidate each data variable takes
  let Good := fun (v : IRI) (l : Literal) =>
    (∃ p, (sourceProperties r v).head? = some p ∧ (p, l) ∈ F) ∧ σD v = I.literalValue l ∧
      (decodeLiteral l).isSome = true
  let choice : IRI → Literal := fun v =>
    if hv : ∃ l, Good v l then Classical.choose hv else ⟨"", ""⟩
  have hsrcv : ∀ v ∈ r.bodyNonBuiltinDVars, ∀ q ∈ sourceProperties r v,
      ∃ l, (q, l) ∈ F ∧ σD v = I.literalValue l ∧ (decodeLiteral l).isSome = true := by
    intro v hv q hq
    obtain ⟨x, hx⟩ := mem_sourceProperties hq
    exact hsrc v hv q hq _ (hbody _ hx).2
  have hchoice : ∀ v ∈ r.bodyNonBuiltinDVars, ∀ lits, candidateLits F r v = .ok lits →
      choice v ∈ lits ∧ Good v (choice v) := by
    intro v hv lits hl
    cases hs : sourceProperties r v with
    | nil => simp [candidateLits, hs] at hl
    | cons p ps =>
      obtain ⟨l, hpl, hvl, hdl⟩ := hsrcv v hv p (by simp [hs])
      have hex : ∃ l, Good v l := ⟨l, ⟨p, by simp [hs], hpl⟩, hvl, hdl⟩
      have hg : Good v (choice v) := by
        simp only [choice, dif_pos hex]; exact Classical.choose_spec hex
      obtain ⟨⟨p', hp', hpl'⟩, hvl', hdl'⟩ := hg
      simp only [hs, List.head?_cons, Option.some.injEq] at hp'
      subst hp'
      refine ⟨mem_candidateLits hs hpl' (fun prop hprop => ?_) hl, ⟨_, by simp [hs], hpl'⟩, hvl', hdl'⟩
      obtain ⟨l2, hm2, hv2, hd2⟩ := hsrcv v hv prop (by simp [hs, hprop])
      exact ⟨l2, hm2, decodeLiteral_eq_of_value (I := I) hdl' hd2 (hvl'.symm.trans hv2)⟩
  simp only [groundConcreteRule, bind, Except.bind] at h
  split at h
  · cases h
  simp only [pure, Except.pure] at h
  cases hd : dataEnvs F r [[]] r.bodyNonBuiltinDVars with
  | error e => rw [hd] at h; cases h
  | ok envs? =>
    rw [hd] at h
    obtain ⟨envsD, rfl, envD, henvD, hq⟩ := dataEnvs_complete choice hd
      (fun v hv lits hl => (hchoice v hv lits hl).1) [] (List.mem_singleton_self _)
    have hq' : ∀ q ∈ envD, q.1 ∈ r.bodyNonBuiltinDVars ∧ q.2 = choice q.1 := fun q hm =>
      (hq q hm).resolve_left nofun
    -- `choice` is good on every bound variable
    have hgood : ∀ q ∈ envD, Good q.1 q.2 := by
      intro q hm
      obtain ⟨hv, hc⟩ := hq' q hm
      cases hs : sourceProperties r q.1 with
      | nil =>
        exfalso
        -- the variable has a source: it sits in a non-built-in body atom
        obtain ⟨pr, x, hmem⟩ := mem_bodyNonBuiltinDVars hok hv
        have : pr ∈ sourceProperties r q.1 ∨ pr = topDataProperty := by
          by_cases ht : pr = topDataProperty
          · exact .inr ht
          · left
            simp only [sourceProperties, List.mem_eraseDups, List.mem_filterMap]
            exact ⟨_, hmem, by simp [ht]⟩
        rcases this with h1 | h1
        · rw [hs] at h1; cases h1
        · -- a variable read only from `owl:topDataProperty` has no candidates
          have hl := dataEnvs_candidate hd _ hv
          obtain ⟨lits, hl⟩ := hl
          simp [candidateLits, hs] at hl
      | cons p ps =>
        obtain ⟨lits, hl⟩ := dataEnvs_candidate hd _ hv
        rw [hc]; exact (hchoice _ hv lits hl).2
    have hagD : EnvAgree I envD σD := by
      intro v l hv
      exact (hgood _ (mem_of_lookup hv)).2.1
    have heD : EnvOwl envD := by
      intro q hm
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hgood q hm).2.2
      exact ⟨a, decodeBuiltinLiteral_of_decode ha⟩
    dsimp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
      obtain ⟨hn, hv⟩ := hc
      obtain ⟨v, hv'⟩ := List.exists_mem_of_ne_nil _ hv
      obtain ⟨a, ha, -⟩ := hbound v hv'
      rw [hn] at ha; cases ha
    simp only [↓reduceIte] at h
    obtain ⟨envI, henvI, hlk⟩ := allVarAssignments_complete (restrictData I keep htop)
      (SROIQD.nodup_eraseDups_list _) σI hbound
    cases hm : ((allVarAssignments namedInds r.iVars).flatMap
        fun envI => envsD.map fun envD => (envI, envD)).mapM (fun x =>
          groundConcreteInstance true
            (r.subst (x.1.map fun (p : IRI × IRI) => (p.1, Individual.named p.2)) []) x.2) with
    | error e => rw [hm] at h; cases h
    | ok results =>
      rw [hm] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨⟨axs1, hd1⟩, hres, hinst⟩ := mapM_except_of_mem hm (envI, envD)
        (List.mem_flatMap.mpr ⟨envI, henvI, List.mem_map.mpr ⟨envD, henvD, rfl⟩⟩)
      let envN := envI.map fun (p : IRI × IRI) => (p.1, Individual.named p.2)
      have hagI : ∀ v ∈ r.iVars, applyEnvI (restrictData I keep htop) envN σI v = σI v := by
        intro v hv
        obtain ⟨a, -, hl, hσ⟩ := hlk v hv
        simp only [applyEnvI, envN, lookup_map_named hl]
        exact hσ.symm
      have hsubst : ∀ a, (∀ v ∈ a.iVars, v ∈ r.iVars) →
          (atomHolds realBuiltinSem (restrictData I keep htop) σI σD (a.subst envN []) ↔
            atomHolds realBuiltinSem (restrictData I keep htop) σI σD a) := by
        intro a hav
        rw [atomHolds_subst_iff, applyEnvD_nil]
        exact atomHolds_iVars_congr _ _ (fun v hv => hagI v (hav v hv))
      have hconc := groundConcreteInstance_complete I keep htop P hP
        (rI := r.subst envN []) (envD := envD)
        (fun a ha => by obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha; exact atomOK_subst _ (hok a0 ha0))
        (fun a ha => by obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha; exact classAtomOK_subst _ _ (hcb a0 ha0))
        (fun a ha => by obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha; exact classAtomOK_subst _ _ (hch a0 ha0))
        heD hinst
        (fun ax hax => hI ax (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_, hres, hax⟩)))
        (fun q hq => hkeep q (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_, hres, hq⟩)))
        σI σD hagD
        (fun a ha => by
          obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
          exact (hsubst a0 (fun v hv => iVars_mem_of_body ha0 hv)).mpr (hbody a0 ha0))
      intro a ha
      exact (hsubst a (fun v hv => iVars_mem_of_head ha hv)).mp (hconc _ (List.mem_map_of_mem ha))

end RuleComplete

section Rounds

variable (sub : List (IRI × IRI)) (namedInds : List IRI) (inputs : List ConcreteRuleInput)
variable (keepB : IRI × Literal → Bool)

/-- The input was last grounded on candidates that agree with `facts` on its source properties,
    its axioms are in `lowered`, and the values its heads produce are in `facts`. -/
def RoundDone (facts : DataCandidates) (lowered : List (Axiom × SWRLRule))
    (inp : ConcreteRuleInput) : Prop :=
  ∃ F' axs outs, (∀ f : IRI × Literal, f.1 ∈ inp.2.2 → (f ∈ F' ↔ f ∈ facts)) ∧
    groundConcreteRule F' namedInds inp.2.1 true = .ok (axs, outs) ∧
    (∀ a ∈ axs, (a, inp.1) ∈ lowered) ∧
    ∀ f ∈ expandDataCandidates sub outs, keepB f = true → f ∈ facts

end Rounds

/-- What `concreteDataClosed` guarantees, for `P := concreteSourceProps o rules`. -/
structure ClosedFacts (o : Ontology) (rules : List SWRLRule) (P : List IRI) : Prop where
  src : ∀ r ∈ (rules.map rollupLocalDataVars).filter needsConcreteGrounding,
    ∀ v ∈ r.bodyNonBuiltinDVars, ∀ q ∈ sourceProperties r v, q ∈ P
  down : ∀ p q, (p, q) ∈ dataPropertyClosure o → q ∈ P → p ∈ P
  top : P.contains topDataProperty = false
  axioms : ∀ a ∈ o, axiomDataOpen P a = false
  lits : ∀ a ∈ o, (Profile.axiomSig a).data.any P.contains = true →
    ∀ l ∈ axiomLiterals a, (decodeLiteral l).isSome = true
  body : ∀ r ∈ rules.map rollupLocalDataVars, ∀ a ∈ r.body, ClassAtomOK P false a
  head : ∀ r ∈ rules.map rollupLocalDataVars, ∀ a ∈ r.head, ClassAtomOK P true a
  values : ∀ r ∈ rules.map rollupLocalDataVars, ∀ a ∈ r.body ++ r.head, atomValueOpen P a = false

end Sabrina.OWL2.SWRL
