import Sabrina.Services.Rules.SWRLDataTransport
import Proofs.Semantics.OWL2.DirectSemantics

/-! Proofs about `Sabrina.Services.Rules.SWRLDataTransport`. -/

namespace Sabrina.OWL2.SWRL.DataTransport

variable {dm : DatatypeMap}

variable {i : Interpretation dm} (t : Transport i)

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
