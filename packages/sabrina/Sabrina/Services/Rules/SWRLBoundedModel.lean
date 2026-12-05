import Sabrina.Services.Rules.SWRLDataTransport
import Sabrina.Services.Rules.SWRLValueBounds

/-! Extend the finite SWRL number compression to an injective data map. The
map fixes non-natural values and the prefix through the anchor. Since the
map is defined on the whole datatype domain, unobserved edges cannot collide
with compressed slot values during the OWL interpretation transport. -/

namespace Sabrina.OWL2.SWRL.ValueBounds

open Sabrina.OWL2.Datatypes

private def swap {α : Type} [DecidableEq α] (x y a : α) : α :=
  if a = x then y else if a = y then x else a

private theorem swap_twice {α : Type} [DecidableEq α] (x y a : α) :
    swap x y (swap x y a) = a := by
  by_cases h : x = y
  · subst y
    by_cases ha : a = x <;> simp [swap, ha]
  by_cases hx : a = x
  · subst a
    simp [swap, Ne.symm h]
  by_cases hy : a = y
  · subst a
    simp [swap, Ne.symm h]
  · simp [swap, hx, hy]

/-- Extend an injective map on finitely many values. The fixed points may
    themselves constitute an infinite set. -/
private theorem extend {α : Type} (xs : List α) (target : α → α) (keep : α → Prop)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, target a = target b → a = b)
    (stays : ∀ a ∈ xs, keep (target a) ↔ keep a)
    (fixed : ∀ a ∈ xs, keep a → target a = a) :
    ∃ f : α → α, (∀ a b, f a = f b → a = b) ∧
      (∀ a ∈ xs, f a = target a) ∧ (∀ a, keep a → f a = a) := by
  classical
  induction xs with
  | nil => exact ⟨id, fun _ _ h => h, by simp, fun _ _ => rfl⟩
  | cons x xs ih =>
    have tailMem {a : α} (ha : a ∈ xs) : a ∈ x :: xs := List.mem_cons_of_mem x ha
    obtain ⟨g, ginj, gtail, gkeep⟩ := ih
      (fun a ha b hb => inj a (tailMem ha) b (tailMem hb))
      (fun a ha => stays a (tailMem ha)) (fun a ha => fixed a (tailMem ha))
    have hx : x ∈ x :: xs := List.mem_cons_self ..
    by_cases hm : x ∈ xs
    · exact ⟨g, ginj, fun a ha => gtail a (List.mem_cons.mp ha |>.elim
        (fun he => he.symm ▸ hm) id), gkeep⟩
    by_cases hk : keep x
    · refine ⟨g, ginj, ?_, gkeep⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (gkeep _ hk).trans (fixed _ hx hk).symm
      · exact gtail a ha
    refine ⟨fun a => swap (g x) (target x) (g a), ?_, ?_, ?_⟩
    · intro a b he
      apply ginj a b
      simpa only [swap_twice] using congrArg (swap (g x) (target x)) he
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simp [swap]
      · have h1 : g a ≠ g x := fun he => hm ((ginj a x he) ▸ ha)
        have h2 : g a ≠ target x := fun he =>
          hm ((inj a (tailMem ha) x hx ((gtail a ha).symm.trans he)) ▸ ha)
        exact (show swap (g x) (target x) (g a) = g a by simp [swap, h1, h2]).trans
          (gtail a ha)
    · intro a ha
      have h1 : g a ≠ g x := fun he => hk ((ginj a x he) ▸ ha)
      have h2 : g a ≠ target x := fun he =>
        hk ((stays x hx).mp ((gkeep a ha).symm.trans he ▸ ha))
      exact (show swap (g x) (target x) (g a) = g a by simp [swap, h1, h2]).trans
        (gkeep a ha)

/-- Natural numbers as data elements of an OWL interpretation. -/
def naturalValue (i : Interpretation realDatatypeMap) (n : Nat) : i.Data :=
  i.embedValue (.inl (.number (Rat.ofInt n)))

theorem naturalValue_injective (i : Interpretation realDatatypeMap) {a b : Nat}
    (h : naturalValue i a = naturalValue i b) : a = b := by
  have hr := Value.number.inj (Sum.inl.inj (i.embedValue_injective h))
  exact Int.ofNat.inj (by simpa using congrArg Rat.num hr)

/-- The domain map agrees with compression on every observed value. Only
    natural numbers above the anchor can be moved, and moved values stay in
    that same region. -/
theorem exists_data_map (i : Interpretation realDatatypeMap) (anchor : Nat) (slots : List Nat) :
    ∃ f : i.Data → i.Data, (∀ a b, f a = f b → a = b) ∧
      (∀ n ∈ slots, f (naturalValue i n) = naturalValue i (compact anchor slots n)) ∧
      (∀ a, (¬ ∃ n > anchor, naturalValue i n = a) → f a = a) := by
  classical
  let xs := slots.map (naturalValue i)
  let keep := fun a => ¬ ∃ n > anchor, naturalValue i n = a
  let target := fun a =>
    if h : ∃ n, naturalValue i n = a
    then naturalValue i (compact anchor slots (Classical.choose h))
    else a
  have target_nat (n : Nat) :
      target (naturalValue i n) = naturalValue i (compact anchor slots n) := by
    have h : ∃ m, naturalValue i m = naturalValue i n := ⟨n, rfl⟩
    have hn : Classical.choose h = n := naturalValue_injective i (Classical.choose_spec h)
    simp only [target, dite_eq_left h, hn]
  have keep_nat (n : Nat) : keep (naturalValue i n) ↔ n ≤ anchor := by
    constructor
    · intro h
      exact Nat.le_of_not_gt fun hn => h ⟨n, hn, rfl⟩
    · rintro h ⟨m, hm, he⟩
      exact Nat.not_lt_of_ge (naturalValue_injective i he ▸ h) hm
  have hinj : ∀ a ∈ xs, ∀ b ∈ xs, target a = target b → a = b := by
    intro a ha b hb he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    rw [target_nat, target_nat] at he
    exact congrArg (naturalValue i) ((compact_eq_iff hx hy).mp (naturalValue_injective i he))
  have hstays : ∀ a ∈ xs, keep (target a) ↔ keep a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    rw [target_nat, keep_nat, keep_nat]
    refine ⟨fun h => Nat.le_of_not_gt fun he => Nat.not_lt_of_ge h (compact_above hx he), ?_⟩
    intro h
    rwa [compact_fixed slots h]
  have hfixed : ∀ a ∈ xs, keep a → target a = a := by
    intro a ha hk
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    rw [target_nat, compact_fixed slots ((keep_nat x).mp hk)]
  obtain ⟨f, fi, fs, fk⟩ := extend xs target keep hinj hstays hfixed
  exact ⟨f, fi, fun n hn => (fs _ (List.mem_map_of_mem hn)).trans (target_nat n), fk⟩

/-- The compaction is applied only at objects denoted by the supplied names.
    The membership test uses object denotations so aliases share one map. -/
structure NamedCompaction (i : Interpretation realDatatypeMap)
    (names : List IRI) (anchor : Nat) (slots : List Nat) where
  transport : DataTransport.Transport i
  injective : ∀ x a b, transport.value x a = transport.value x b → a = b
  mapNamed : ∀ {a}, a ∈ names → ∀ n ∈ slots,
    transport.value (i.individuals (.named a)) (naturalValue i n) =
      naturalValue i (compact anchor slots n)
  fixOther : ∀ x, (¬ ∃ a ∈ names, i.individuals (.named a) = x) →
    ∀ y, transport.value x y = y
  fixValue : ∀ x y, (¬ ∃ n > anchor, naturalValue i n = y) → transport.value x y = y

theorem exists_named_compaction (i : Interpretation realDatatypeMap)
    (names : List IRI) (anchor : Nat) (slots : List Nat) :
    Nonempty (NamedCompaction i names anchor slots) := by
  classical
  obtain ⟨f, fi, fs, fk⟩ := exists_data_map i anchor slots
  let listed := fun x => ∃ a ∈ names, i.individuals (.named a) = x
  let rename := fun x y => if listed x then f y else y
  have hInjective (x : i.Object) (a b : i.Data) (h : rename x a = rename x b) : a = b := by
    by_cases hx : listed x
    · exact fi a b (by simpa [rename, hx] using h)
    · simpa [rename, hx] using h
  let t : DataTransport.Transport i := ⟨rename, by
    intro p q x a b _ _ _ _
    exact hInjective x a b⟩
  refine ⟨{
    transport := t
    injective := hInjective
    mapNamed := ?_
    fixOther := ?_
    fixValue := ?_
  }⟩
  · intro a ha n hn
    change rename (i.individuals (.named a)) (naturalValue i n) = _
    have hx : listed (i.individuals (.named a)) := ⟨a, ha, rfl⟩
    simpa [rename, hx] using fs n hn
  · intro x hx y
    change rename x y = y
    simp [rename, show ¬ listed x from hx]
  · intro x y hy
    change rename x y = y
    by_cases hx : listed x <;> simp [rename, hx, fk y hy]

variable {i : Interpretation realDatatypeMap} {names : List IRI} {anchor : Nat} {slots : List Nat}
  (c : NamedCompaction i names anchor slots)

theorem NamedCompaction.literalCompatible (p : IRI) (l : Literal)
    (hl : ¬ ∃ n > anchor, naturalValue i n = i.literalValue l) :
    c.transport.literalCompatible p l := by
  intro x y _
  by_cases hp : p = topDataProperty
  · simp [DataTransport.Transport.mapValue, hp]
  have hfix : c.transport.value x (i.literalValue l) = i.literalValue l :=
    c.fixValue x _ hl
  constructor
  · intro he
    exact c.injective x _ _
      ((show c.transport.value x y = i.literalValue l by
        simpa [DataTransport.Transport.mapValue, hp] using he).trans hfix.symm)
  · rintro rfl
    simpa [DataTransport.Transport.mapValue, hp] using hfix

theorem NamedCompaction.bounded_edges {p a : IRI} (hp : p ≠ topDataProperty) (ha : a ∈ names)
    (source : ∀ v, i.dataProperties p (i.individuals (.named a)) v →
      ∃ n ∈ slots, v = naturalValue i n) :
    ∀ v, c.transport.interpretation.dataProperties p (i.individuals (.named a)) v →
      ∃ n ≤ anchor + 2 * slots.length, v = naturalValue i n := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨n, hn, rfl⟩ := source v hv
  refine ⟨_, compact_bound anchor slots n, ?_⟩
  change c.transport.mapValue p (i.individuals (.named a)) (naturalValue i n) =
    naturalValue i (compact anchor slots n)
  simpa [DataTransport.Transport.mapValue, hp] using c.mapNamed ha n hn

/-- Transport an active successor implication between two named slots. The
    original head supplies the successor value, even when the input slot is
    the only value visible in the new rule's premise. -/
theorem NamedCompaction.successor_edge {p q a b : IRI}
    (hp : p ≠ topDataProperty) (hq : q ≠ topDataProperty) (ha : a ∈ names) (hb : b ∈ names)
    (inSlots : ∀ v, i.dataProperties p (i.individuals (.named a)) v →
      ∃ n ∈ slots, v = naturalValue i n)
    (outSlots : ∀ v, i.dataProperties q (i.individuals (.named b)) v →
      ∃ n ∈ slots, v = naturalValue i n)
    (step : ∀ n, i.dataProperties p (i.individuals (.named a)) (naturalValue i n) →
      i.dataProperties q (i.individuals (.named b)) (naturalValue i (n + 1))) :
    ∀ n, c.transport.interpretation.dataProperties p (i.individuals (.named a))
      (naturalValue i n) → c.transport.interpretation.dataProperties q (i.individuals (.named b))
      (naturalValue i (n + 1)) := by
  rintro m ⟨v, hv, he⟩
  obtain ⟨n, hn, rfl⟩ := inSlots v hv
  have hm : compact anchor slots n = m := naturalValue_injective i
    ((c.mapNamed ha n hn).symm.trans (by simpa [DataTransport.Transport.mapValue, hp] using he))
  have hout := step n hv
  obtain ⟨k, hk, hkval⟩ := outSlots _ hout
  have heq := naturalValue_injective i hkval
  subst k
  refine ⟨_, hout, ?_⟩
  change c.transport.mapValue q (i.individuals (.named b)) (naturalValue i (n + 1)) =
    naturalValue i (m + 1)
  rw [DataTransport.Transport.mapValue, ite_eq_right hq, c.mapNamed hb (n + 1) hk,
    (compact_succ_iff hn hk).mpr rfl, hm]

theorem NamedCompaction.topRangeCompatible (p : IRI) :
    c.transport.rangeCompatible p (.datatype literalDatatype) :=
  fun _ y _ => ⟨fun _ => i.literalDatatypeExt y, fun _ => i.literalDatatypeExt _⟩

private theorem naturalValue_integerRange {dt : IRI} {bounds : IntegerBounds}
    (h : integerBounds dt = some bounds) (i : Interpretation realDatatypeMap) (n : Nat) :
    dataHolds i (naturalValue i n) (.datatype dt) ↔ bounds.contains n := by
  change i.datatypes dt (naturalValue i n) ↔ _
  rw [i.datatypeAgreement dt (integerBounds_supported h)]
  constructor
  · rintro ⟨v, hv, he⟩
    have he' := i.embedValue_injective he
    change v = .inl (.number (Rat.ofInt n)) at he'
    subst v
    obtain ⟨z, hz, hnum⟩ := (valueSpace_integerSubtype_iff h _).mp hv.2
    have hn : (n : Int) = z := by
      simpa using congrArg Rat.num (Value.number.inj hnum)
    exact hn.symm ▸ hz
  · intro hn
    exact ⟨.inl (.number (Rat.ofInt n)),
      ⟨rfl, (valueSpace_integerSubtype_iff h _).mpr ⟨n, hn, rfl⟩⟩, rfl⟩

/-- Forward preservation suffices for a property range axiom. The lower
    cutoff must be in the fixed prefix or at its first successor. Upper
    cutoffs need no anchoring because observed values never increase. -/
theorem NamedCompaction.integerRange {p dt : IRI} {bounds : IntegerBounds}
    (h : integerBounds dt = some bounds)
    (lower : bounds.lower.elim True (fun lo => lo ≤ (anchor : Int) + 1))
    (source : ∀ a ∈ names, ∀ v, i.dataProperties p (i.individuals (.named a)) v →
      ∃ n ∈ slots, v = naturalValue i n) :
    c.transport.axiomCompatible (.dataPropertyRange p (.datatype dt)) := by
  intro x y he hy
  by_cases hp : p = topDataProperty
  · simpa [DataTransport.Transport.mapValue, hp] using hy
  by_cases hx : ∃ a ∈ names, i.individuals (.named a) = x
  · obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨n, hn, rfl⟩ := source a ha y he
    rw [DataTransport.Transport.mapValue, ite_eq_right hp, c.mapNamed ha n hn]
    have orig := (naturalValue_integerRange h i n).mp hy
    apply (naturalValue_integerRange h i (compact anchor slots n)).mpr
    by_cases hfixed : n ≤ anchor
    · rwa [compact_fixed slots hfixed]
    have hmin := compact_above hn (Nat.lt_of_not_ge hfixed)
    have hmax := compact_le_original anchor slots n
    rcases bounds with ⟨lo, hi⟩
    cases lo <;> cases hi <;> simp_all [IntegerBounds.contains] <;> omega
  · simpa [DataTransport.Transport.mapValue, hp, c.fixOther x hx y] using hy

/-- Restrict the indicated properties only at objects denoted by rule names.
    Existential witnesses elsewhere in the OWL model retain their data values. -/
def namedRangeAxioms (names props : List IRI) (values : List Literal) : Ontology :=
  props.map fun p =>
    .subClassOf (.oneOf (names.map Individual.named)) (.dataAll p (.oneOf values))

theorem namedRangeAxioms_holds_iff (j : Interpretation realDatatypeMap)
    (names props : List IRI) (values : List Literal) :
    satisfies j (namedRangeAxioms names props values) ↔
      ∀ p ∈ props, ∀ a ∈ names, ∀ v, j.dataProperties p (j.individuals (.named a)) v →
        ∃ l ∈ values, j.literalValue l = v := by
  constructor
  · intro h p hp a ha v hv
    have hr := h _ (List.mem_map_of_mem hp)
    exact hr _ ⟨.named a, List.mem_map_of_mem ha, rfl⟩ v hv
  · intro h ax hax
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hax
    rintro x ⟨a, ha, rfl⟩ v hv
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
    exact h p hp n hn v hv

/-- Add nominal range axioms to an OWL model whose named data slots satisfy
    the source coverage and observation checks. In the reverse direction
    the new model is already a model of the original OWL axioms. -/
theorem NamedCompaction.satisfies_bounded_extension {o : Ontology}
    (original : satisfies i o) (compatible : ∀ ax ∈ o, c.transport.axiomCompatible ax)
    (props : List IRI) (htop : topDataProperty ∉ props) (literals : List Literal)
    (coverage : ∀ n ≤ anchor + 2 * slots.length,
      ∃ l ∈ literals, i.literalValue l = naturalValue i n)
    (source : ∀ p ∈ props, ∀ a ∈ names, ∀ v,
      i.dataProperties p (i.individuals (.named a)) v → ∃ n ∈ slots, v = naturalValue i n) :
    satisfies c.transport.interpretation (o ++ namedRangeAxioms names props literals) := by
  have newO := c.transport.satisfies compatible original
  have bounded : satisfies c.transport.interpretation (namedRangeAxioms names props literals) := by
    apply (namedRangeAxioms_holds_iff _ _ _ _).mpr
    intro p hp a ha v hv
    have hptop : p ≠ topDataProperty := fun eq => htop (eq ▸ hp)
    obtain ⟨n, hn, hval⟩ := c.bounded_edges hptop ha (source p hp a ha) v hv
    obtain ⟨l, hl, he⟩ := coverage n hn
    exact ⟨l, hl, he.trans hval.symm⟩
  intro ax hax
  exact (List.mem_append.mp hax).elim (newO ax) (bounded ax)

#print axioms exists_data_map
#print axioms exists_named_compaction
#print axioms NamedCompaction.bounded_edges
#print axioms NamedCompaction.successor_edge
#print axioms NamedCompaction.integerRange
#print axioms NamedCompaction.satisfies_bounded_extension

end Sabrina.OWL2.SWRL.ValueBounds
