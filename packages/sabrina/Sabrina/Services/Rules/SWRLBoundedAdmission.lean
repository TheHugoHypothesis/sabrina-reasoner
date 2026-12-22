import Sabrina.Services.Rules.SWRLBoundedModel
import Sabrina.Services.Rules.SWRLReduction
import Sabrina.Logics.ALCH.Hierarchy

/-! Checked admission for the finite natural number slots used by bounded SWRL. -/

namespace Sabrina.OWL2.SWRL.ValueBounds

open Sabrina.OWL2.Datatypes

private def directInclusions (o : Ontology) : List (IRI × IRI) :=
  o.flatMap fun
    | .subDataProperty p q => [(p, q)]
    | .equivalentDataProperties ps => ps.flatMap fun p => ps.map (p, ·)
    | _ => []

private theorem directInclusions_sound {i : Interpretation realDatatypeMap} {o : Ontology}
    (ho : satisfies i o) {a b : IRI} (he : (a, b) ∈ directInclusions o) :
    axiomHolds i (.subDataProperty a b) := by
  obtain ⟨ax, hax, he⟩ := List.mem_flatMap.mp he
  cases ax <;> simp only [List.not_mem_nil] at he
  case subDataProperty p q =>
    have hs : (a, b) = (p, q) := List.mem_singleton.mp he
    cases hs
    exact ho _ hax
  case equivalentDataProperties ps =>
    obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
    obtain ⟨q, hq, he⟩ := List.mem_map.mp he
    cases he
    exact fun x y => (ho _ hax a hp b hq x y).mp

/-- Reflexive inclusion, including aliases introduced by equivalent properties. -/
def dataIncludes (o : Ontology) (p q : IRI) : Bool :=
  p == q || (Sabrina.ALCH.closeIndexed (directInclusions o)).contains (p, q)

theorem dataIncludes_sound {i : Interpretation realDatatypeMap} {o : Ontology}
    (ho : satisfies i o) {p q : IRI} (h : dataIncludes o p q = true) :
    axiomHolds i (.subDataProperty p q) := by
  simp only [dataIncludes, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
    Sabrina.ALCH.closeIndexed_eq] at h
  rcases h with rfl | h
  · exact fun _ _ he => he
  · exact Sabrina.ALCH.close_sound (R := fun p q => axiomHolds i (.subDataProperty p q))
      (directInclusions_sound ho) (fun a b _ _ h => b _ _ (a _ _ h)) h

private def functionalityBasis (o : Ontology) : List IRI :=
  o.filterMap fun
    | .functionalDataProperty p => some p
    | .dataPropertyDomain p c =>
      if o.contains (.subClassOf c (.dataExact 1 p (.datatype literalDatatype))) then some p
      else none
    | _ => none

private theorem functionalityBasis_sound {i : Interpretation realDatatypeMap} {o : Ontology}
    (ho : satisfies i o) {p : IRI} (h : p ∈ functionalityBasis o) :
    axiomHolds i (.functionalDataProperty p) := by
  obtain ⟨ax, hax, h⟩ := List.mem_filterMap.mp h
  cases ax <;> simp only [reduceCtorEq] at h
  case functionalDataProperty q =>
    cases h
    exact ho _ hax
  case dataPropertyDomain q c =>
    split at h
    next found =>
      cases h
      exact functional_of_domain_and_unqualified_one i _ c (ho _ hax)
        (ho _ (List.contains_iff_mem.mp found))
    next => contradiction

private def hasNonnegativeRange (o : Ontology) (p : IRI) : Bool :=
  o.any fun
    | .dataPropertyRange q (.datatype dt) =>
      dataIncludes o p q && (integerBounds dt).any fun b =>
        b.lower.any fun lo => decide (0 ≤ lo)
    | _ => false

private theorem hasNonnegativeRange_sound {i : Interpretation realDatatypeMap} {o : Ontology}
    (ho : satisfies i o) {p : IRI} (h : hasNonnegativeRange o p = true) :
    ∀ x v, i.dataProperties p x v → ∃ n, v = naturalValue i n := by
  obtain ⟨ax, hax, h⟩ := List.any_eq_true.mp h
  cases ax <;> try contradiction
  case dataPropertyRange q r =>
    cases r <;> try contradiction
    case datatype dt =>
      obtain ⟨hincl, hr⟩ := Bool.and_eq_true_iff.mp h
      cases e : integerBounds dt with
      | none => simp [e, Option.any] at hr
      | some bs =>
        cases el : bs.lower with
        | none => simp [e, el, Option.any] at hr
        | some lo =>
          have hlo : 0 ≤ lo := by simpa [e, el, Option.any] using hr
          intro x v he
          have ht := ho _ hax x v (dataIncludes_sound ho hincl x v he)
          have sat := (i.datatypeAgreement dt (integerBounds_supported e) v).mp ht
          obtain ⟨w, hw, hval⟩ := sat
          cases w with
          | inr cut =>
            have hdt : dt = owlReal := hw
            subst dt
            simp [show integerBounds owlReal = none by decide] at e
          | inl w =>
            obtain ⟨z, hz, rfl⟩ := (valueSpace_integerSubtype_iff e w).mp hw.2
            have hzlo : lo ≤ z := by
              simpa [IntegerBounds.contains, el] using hz.1
            exact ⟨z.toNat, by simpa [naturalValue, Value.integer,
              Int.toNat_of_nonneg (Int.le_trans hlo hzlo)] using hval.symm⟩

/-- A property contributes at most one natural number per named subject, as
    justified by the asserted data hierarchy, range, and cardinality axioms. -/
def checkSlot (o : Ontology) (p : IRI) : Bool :=
  p != topDataProperty && (functionalityBasis o).any (dataIncludes o p) &&
    hasNonnegativeRange o p

theorem checkSlot_sound {i : Interpretation realDatatypeMap} {o : Ontology}
    (ho : satisfies i o) {p : IRI} (h : checkSlot o p = true) :
    p ≠ topDataProperty ∧ axiomHolds i (.functionalDataProperty p) ∧
      ∀ x v, i.dataProperties p x v → ∃ n, v = naturalValue i n := by
  obtain ⟨h0, hr⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hTop, hf⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨q, hq, hinc⟩ := List.any_eq_true.mp hf
  have sub := dataIncludes_sound ho hinc
  refine ⟨bne_iff_ne.mp hTop, ?_, hasNonnegativeRange_sound ho hr⟩
  exact fun x a b ha hb =>
    functionalityBasis_sound ho hq x a b (sub x a ha) (sub x b hb)

private theorem slotValue_exists {i : Interpretation realDatatypeMap} {o : Ontology}
    (ho : satisfies i o) {p : IRI} (h : checkSlot o p = true) (a : IRI) :
    ∃ vals : List Nat, vals.length ≤ 1 ∧
      ∀ v, i.dataProperties p (i.individuals (.named a)) v →
        ∃ n ∈ vals, v = naturalValue i n := by
  rcases checkSlot_sound ho h with ⟨_, hf, hr⟩
  classical
  by_cases he : ∃ v, i.dataProperties p (i.individuals (.named a)) v
  · obtain ⟨v, hv⟩ := he
    obtain ⟨n, hn⟩ := hr _ v hv
    exact ⟨[n], by simp, fun w hw => ⟨n, by simp, (hf _ _ _ hw hv).trans hn⟩⟩
  · exact ⟨[], by simp, fun v hv => (he ⟨v, hv⟩).elim⟩

/-- Extract just the natural number values observed at the named edges. The
    resulting list is bounded by the number of name and property pairs. -/
theorem extractSlots {i : Interpretation realDatatypeMap} {o : Ontology}
    (ho : satisfies i o) (names props : List IRI)
    (h : props.all (checkSlot o) = true) :
    ∃ slots : List Nat, slots.length ≤ names.length * props.length ∧
      ∀ p ∈ props, ∀ a ∈ names, ∀ v, i.dataProperties p (i.individuals (.named a)) v →
        ∃ n ∈ slots, v = naturalValue i n := by
  have oneName (a : IRI) : ∃ slots : List Nat, slots.length ≤ props.length ∧
      ∀ p ∈ props, ∀ v, i.dataProperties p (i.individuals (.named a)) v →
        ∃ n ∈ slots, v = naturalValue i n := by
    induction props with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons p rest ih =>
      have hp := List.all_eq_true.mp h
      have hrest := List.all_eq_true.mpr (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      obtain ⟨tail, ht, htail⟩ := ih hrest
      obtain ⟨head, hh, hhead⟩ := slotValue_exists ho (hp p (List.mem_cons_self ..)) a
      refine ⟨head ++ tail, by simp; omega, ?_⟩
      intro q hq v hv
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨n, hn, he⟩ := hhead v hv
        exact ⟨n, List.mem_append_left _ hn, he⟩
      · obtain ⟨n, hn, he⟩ := htail q hq v hv
        exact ⟨n, List.mem_append_right _ hn, he⟩
  induction names with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a rest ih =>
    obtain ⟨head, hh, hhead⟩ := oneName a
    obtain ⟨tail, ht, htail⟩ := ih
    refine ⟨head ++ tail, by simp [Nat.add_mul]; omega, ?_⟩
    intro p hp b hb v hv
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨n, hn, he⟩ := hhead p hp v hv
      exact ⟨n, List.mem_append_left _ hn, he⟩
    · obtain ⟨n, hn, he⟩ := htail p hp b hb v hv
      exact ⟨n, List.mem_append_right _ hn, he⟩

/-- A functional superproperty covers the values on its subproperties.
    Consider later candidates first so equivalent properties use one slot. -/
def slotRepresentatives (o : Ontology) : List IRI → List IRI
  | [] => []
  | p :: ps =>
    let rest := slotRepresentatives o ps
    if rest.any (dataIncludes o p) then rest else p :: rest

private theorem representatives_subset (o : Ontology) (ps : List IRI) :
    slotRepresentatives o ps ⊆ ps := by
  induction ps with
  | nil => simp [slotRepresentatives]
  | cons p ps ih =>
    intro q hq
    simp only [slotRepresentatives] at hq
    split at hq
    · exact List.mem_cons_of_mem _ (ih hq)
    · rcases List.mem_cons.mp hq with rfl | hm
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hm)

private theorem representatives_cover {i : Interpretation realDatatypeMap} {o : Ontology}
    (m : satisfies i o) {ps : List IRI} {p : IRI} (hp : p ∈ ps) :
    ∃ q ∈ slotRepresentatives o ps, axiomHolds i (.subDataProperty p q) := by
  induction ps with
  | nil => contradiction
  | cons a as ih =>
    simp only [slotRepresentatives]
    split
    next h =>
      rcases List.mem_cons.mp hp with rfl | hp
      · obtain ⟨q, hq, sub⟩ := List.any_eq_true.mp h
        exact ⟨q, hq, dataIncludes_sound m sub⟩
      · exact ih hp
    next =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨p, List.mem_cons_self .., fun _ _ edge => edge⟩
      · obtain ⟨q, hq, sub⟩ := ih hp
        exact ⟨q, List.mem_cons_of_mem _ hq, sub⟩

private theorem extractCoveredSlots {i : Interpretation realDatatypeMap} {o : Ontology}
    (m : satisfies i o) (names props : List IRI) (good : props.all (checkSlot o) = true) :
    ∃ slots : List Nat, slots.length ≤ names.length * (slotRepresentatives o props).length ∧
      ∀ p ∈ props, ∀ a ∈ names, ∀ v, i.dataProperties p (i.individuals (.named a)) v →
        ∃ n ∈ slots, v = naturalValue i n := by
  have h := List.all_eq_true.mpr fun _ h => List.all_eq_true.mp good _ (representatives_subset o props h)
  obtain ⟨ss, len, covers⟩ := extractSlots m names (slotRepresentatives o props) h
  refine ⟨ss, len, ?_⟩
  intro p hp a ha v hv
  obtain ⟨q, hq, sub⟩ := representatives_cover m hp
  exact covers q hq a ha v (sub _ _ hv)

private def protectedLiteral (anchor : Nat) (l : Literal) : Bool :=
  match decodeLiteral l with
  | none => false
  | some (.number q) => decide (q.num ≤ (anchor : Int))
  | some _ => true

private theorem protectedLiteral_sound (i : Interpretation realDatatypeMap) {anchor : Nat} {l : Literal}
    (h : protectedLiteral anchor l = true) :
    ¬ ∃ n > anchor, naturalValue i n = i.literalValue l := by
  rintro ⟨n, hn, he⟩
  cases e : decodeLiteral l with
  | none => simp [protectedLiteral, e] at h
  | some v =>
    have hl := i.lexicalAgreement l (.inl v) (by simp [realDatatypeMap, e])
    rw [hl] at he
    have hv : Value.number (Rat.ofInt n) = v := Sum.inl.inj (i.embedValue_injective he)
    subst v
    have hle : (n : Int) ≤ (anchor : Int) := by simpa [protectedLiteral, e] using h
    omega

private def checkClass (anchor : Nat) : ClassExpr → Bool
  | .complement c | .objectSome _ c | .objectAll _ c | .objectMin _ _ c |
    .objectMax _ _ c | .objectExact _ _ c => checkClass anchor c
  | .intersection a b | .union a b => checkClass anchor a && checkClass anchor b
  | .dataSome _ r | .dataAll _ r | .dataMin _ _ r | .dataMax _ _ r | .dataExact _ _ r =>
    decide (r = .datatype literalDatatype)
  | .dataValue _ l => protectedLiteral anchor l
  | _ => true

private theorem checkClass_sound {i : Interpretation realDatatypeMap} {names anchor slots}
    (c : NamedCompaction i names anchor slots) {expr : ClassExpr}
    (h : checkClass anchor expr = true) : c.transport.classCompatible expr := by
  induction expr with
  | complement _ ih | objectSome _ _ ih | objectAll _ _ ih => exact ih h
  | objectMin _ _ _ ih | objectMax _ _ _ ih | objectExact _ _ _ ih => exact ih h
  | intersection _ _ ia ib | union _ _ ia ib =>
    exact ⟨ia (Bool.and_eq_true_iff.mp h).1, ib (Bool.and_eq_true_iff.mp h).2⟩
  | dataSome p r | dataAll p r | dataMin _ p r | dataMax _ p r | dataExact _ p r =>
    have hr : r = .datatype literalDatatype := of_decide_eq_true h
    subst r
    exact c.topRangeCompatible p
  | dataValue p l => exact c.literalCompatible p l (protectedLiteral_sound i h)
  | named _ | oneOf _ | objectValue _ _ | objectSelf _ => trivial

private theorem stringRange {i : Interpretation realDatatypeMap} {names anchor slots}
    (c : NamedCompaction i names anchor slots) (p : IRI) :
    c.transport.axiomCompatible (.dataPropertyRange p (.datatype (xsd "string"))) := by
  intro x y _ hy
  have hb : realDatatypeMap.builtin (xsd "string") := by
    change supportedDatatype (xsd "string") = true
    decide
  have hfix : ¬ ∃ n > anchor, naturalValue i n = y := by
    rintro ⟨n, _, rfl⟩
    obtain ⟨w, hw, he⟩ := (i.datatypeAgreement _ hb _).mp hy
    have hw' : w = .inl (.number (Rat.ofInt n)) := i.embedValue_injective he
    subst w
    obtain ⟨_, h⟩ := (valueSpace_string_iff _).mp hw.2
    cases h
  by_cases hp : p = topDataProperty
  · simpa [DataTransport.Transport.mapValue, hp] using hy
  · simpa [DataTransport.Transport.mapValue, hp, c.fixValue x y hfix] using hy

private def inclusionAllowed (p q : IRI) : Bool :=
  p != topDataProperty || q == topDataProperty

private theorem inclusionAllowed_sound {p q : IRI} (h : inclusionAllowed p q = true) :
    p ≠ topDataProperty ∨ q = topDataProperty := by
  simpa [inclusionAllowed, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] using h

private def cutoffAllowed (anchor : Nat) (b : IntegerBounds) : Bool :=
  b.lower.elim true fun lo => decide (lo ≤ (anchor : Int) + 1)

/-- Check the OWL observations supported by the named data compaction. Integer
    range properties must participate in the finite slot budget. -/
def checkAxiom (anchor : Nat) (props : List IRI) : Axiom → Bool
  | .subClassOf a b => checkClass anchor a && checkClass anchor b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
    cs.all (checkClass anchor)
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c |
    .classAssertion c _ => checkClass anchor c
  | .subDataProperty p q => inclusionAllowed p q
  | .equivalentDataProperties ps => ps.all fun p => ps.all (inclusionAllowed p)
  | .dataPropertyRange p (.datatype dt) =>
    dt == literalDatatype || dt == xsd "string" ||
      (props.contains p && (integerBounds dt).any (cutoffAllowed anchor))
  | .dataPropertyRange _ _ => false
  | .hasKey c _ ps => checkClass anchor c && ps.isEmpty
  | .dataAssertion _ _ l | .negativeDataAssertion _ _ l => protectedLiteral anchor l
  | _ => true

theorem checkAxiom_sound {i : Interpretation realDatatypeMap} {names anchor slots}
    (c : NamedCompaction i names anchor slots) {props : List IRI}
    (source : ∀ p ∈ props, ∀ a ∈ names, ∀ v,
      i.dataProperties p (i.individuals (.named a)) v → ∃ n ∈ slots, v = naturalValue i n)
    {ax : Axiom} (h : checkAxiom anchor props ax = true) : c.transport.axiomCompatible ax := by
  cases ax with
  | subClassOf a b =>
    exact ⟨checkClass_sound c (Bool.and_eq_true_iff.mp h).1,
      checkClass_sound c (Bool.and_eq_true_iff.mp h).2⟩
  | equivalentClasses cs | disjointClasses cs | disjointUnion _ cs =>
    exact fun _ hc => checkClass_sound c (List.all_eq_true.mp h _ hc)
  | objectPropertyDomain _ _ | objectPropertyRange _ _ => exact checkClass_sound c h
  | dataPropertyDomain _ _ | classAssertion _ _ => exact checkClass_sound c h
  | subDataProperty p q => exact inclusionAllowed_sound h
  | equivalentDataProperties ps =>
    exact fun p hp q hq => inclusionAllowed_sound
      (List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq)
  | dataPropertyRange p r =>
    cases r <;> try contradiction
    case datatype dt =>
      have htest : (dt == literalDatatype || dt == xsd "string" ||
        (props.contains p && (integerBounds dt).any (cutoffAllowed anchor))) = true := h
      rcases Bool.or_eq_true_iff.mp htest with hh | hh
      · rcases Bool.or_eq_true_iff.mp hh with ht | hs
        · rw [beq_iff_eq.mp ht]
          exact fun x y he => (c.topRangeCompatible p x y he).mpr
        · rw [beq_iff_eq.mp hs]
          exact stringRange c p
      · obtain ⟨hp, hb⟩ := Bool.and_eq_true_iff.mp hh
        cases e : integerBounds dt with
        | none => simp [e, Option.any] at hb
        | some bounds =>
          have hcut : bounds.lower.elim True (fun lo => lo ≤ (anchor : Int) + 1) := by
            cases hl : bounds.lower <;> simp_all [Option.any, cutoffAllowed]
          exact c.integerRange e hcut (source p (List.contains_iff_mem.mp hp))
  | hasKey expr _ ps =>
    have hc := Bool.and_eq_true_iff.mp h
    have hn : ps = [] := List.isEmpty_iff.mp hc.2
    subst ps
    exact ⟨checkClass_sound c hc.1, by simp⟩
  | dataAssertion p _ l | negativeDataAssertion p _ l =>
    exact c.literalCompatible p l (protectedLiteral_sound i h)
  | _ => trivial

def numericRangeProperties (o : Ontology) : List IRI :=
  (o.filterMap fun
    | .dataPropertyRange p (.datatype d) => if (integerBounds d).isSome then some p else none
    | _ => none).eraseDups

/-- The OWL side of admission is fully executable. A successful check
    supplies a finite set of named numeric edges and a compatible remapping. -/
def checkOntology (o : Ontology) (anchor : Nat) (props : List IRI) : Bool :=
  props.all (checkSlot o) && o.all (checkAxiom anchor props)

theorem checkOntology_sound {i : Interpretation realDatatypeMap} {o : Ontology}
    {anchor : Nat} {props : List IRI} (names : List IRI)
    (ho : satisfies i o) (h : checkOntology o anchor props = true) :
    ∃ slots : List Nat, slots.length ≤ names.length * (slotRepresentatives o props).length ∧
      ∃ c : NamedCompaction i names anchor slots,
        satisfies c.transport.interpretation o ∧
        (∀ p ∈ props, ∀ a ∈ names, ∀ v,
          c.transport.interpretation.dataProperties p (i.individuals (.named a)) v →
            ∃ n ≤ anchor + 2 * (names.length * (slotRepresentatives o props).length), v = naturalValue i n) := by
  obtain ⟨hs, hax⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨slots, hn, source⟩ := extractCoveredSlots ho names props hs
  obtain ⟨c⟩ := exists_named_compaction i names anchor slots
  refine ⟨slots, hn, c, c.transport.satisfies
    (fun _ ha => checkAxiom_sound c source (List.all_eq_true.mp hax _ ha)) ho, ?_⟩
  intro p hp a ha v hv
  have ht := (checkSlot_sound ho (List.all_eq_true.mp hs p hp)).1
  obtain ⟨n, hbound, he⟩ := c.bounded_edges ht ha (source p hp a ha) v hv
  exact ⟨n, by omega, he⟩

/-- Every data variable used by a checked rule either has a source in a body
    data property or is the unique output of a successor atom. -/
def hasBodySource (r : SWRLRule) (v : IRI) : Bool :=
  r.body.any fun
    | .dataPropertyAtom _ _ (.var w) => v == w
    | _ => false

theorem hasBodySource_sound {r : SWRLRule} {v : IRI} (h : hasBodySource r v = true) :
    ∃ p a, SWRLAtom.dataPropertyAtom p a (.var v) ∈ r.body := by
  obtain ⟨atom, ha, h⟩ := List.any_eq_true.mp h
  cases atom <;> try contradiction
  case dataPropertyAtom p a arg =>
    cases arg <;> try contradiction
    case var w =>
      have hw : v = w := beq_iff_eq.mp h
      subst w
      exact ⟨p, a, ha⟩

private def supportedIndividual (names : List IRI) : IArg → Bool
  | .var _ => true
  | .ind (.named a) => names.contains a
  | .ind (.anonymous _ _) => false

private def checkPlainAtom (names props : List IRI) (anchor : Nat) : SWRLAtom → Bool
  | .classAtom c a => checkClass anchor c && supportedIndividual names a
  | .objectPropertyAtom _ a b | .sameIndividualAtom a b | .differentIndividualsAtom a b =>
    supportedIndividual names a && supportedIndividual names b
  | .dataPropertyAtom p a (.var _) => props.contains p && supportedIndividual names a
  | .dataPropertyAtom _ a (.lit l) => protectedLiteral anchor l && supportedIndividual names a
  | _ => false

private def oneLiteral (l : Literal) : Bool :=
  decide (decodeLiteral l = some (.number 1))

theorem oneLiteral_sound (i : Interpretation realDatatypeMap) {l : Literal}
    (h : oneLiteral l = true) : i.literalValue l = naturalValue i 1 := by
  have hd : decodeLiteral l = some (.number 1) := of_decide_eq_true h
  have hone : (1 : Rat) = Rat.ofInt 1 := by decide
  exact i.lexicalAgreement l _ (by simp [realDatatypeMap, hd, hone])

/-- A candidate arithmetic atom and the data variable it can produce. The
    output can also have a body source, in which case this is a comparison. -/
structure SuccessorAtom where
  output : IRI
  input : IRI
  one : Literal
  deriving Repr

def successorAtoms (r : SWRLRule) : Option (Option SuccessorAtom) :=
  match r.body.filter SWRLAtom.isBuiltin with
  | [] => some none
  | [.builtinAtom b [.var out, .var input, .lit k]] =>
    if b == swrlb "add" && oneLiteral k && hasBodySource r input then
      some (some ⟨out, input, k⟩)
    else none
  | _ => none

theorem successorAtoms_sound {r : SWRLRule} {step : SuccessorAtom}
    (h : successorAtoms r = some (some step)) :
    r.body.filter SWRLAtom.isBuiltin =
      [.builtinAtom (swrlb "add") [.var step.output, .var step.input, .lit step.one]] ∧
      oneLiteral step.one = true ∧ hasBodySource r step.input = true := by
  unfold successorAtoms at h
  split at h
  case h_1 => simp at h
  case h_2 _ b out input k he =>
    split at h
    next ht =>
      cases h
      obtain ⟨hb, hi⟩ := Bool.and_eq_true_iff.mp ht
      obtain ⟨hname, hval⟩ := Bool.and_eq_true_iff.mp hb
      exact ⟨by simpa only [beq_iff_eq.mp hname] using he, hval, hi⟩
    next => contradiction
  case h_3 => simp at h

def checkRule (names props : List IRI) (anchor : Nat) (r : SWRLRule) : Bool :=
  match successorAtoms r with
  | none => false
  | some step =>
    (diagnoseDLSafeRule r).isNone &&
      (r.body.filter fun a => !a.isBuiltin).all (checkPlainAtom names props anchor) &&
      r.head.all (checkPlainAtom names props anchor) &&
      r.headDVars.all (fun v => hasBodySource r v || step.any (·.output == v))

/-! ### Model transport for admitted rule bodies and heads -/

section Rules

variable {i : Interpretation realDatatypeMap} {names props : List IRI}
  {anchor : Nat} {slots : List Nat}

private def RuleSlots (i : Interpretation realDatatypeMap)
    (names props : List IRI) (slots : List Nat) : Prop :=
  (∀ p ∈ props, p ≠ topDataProperty) ∧
  ∀ p ∈ props, ∀ a ∈ names, ∀ v, i.dataProperties p (i.individuals (.named a)) v →
    ∃ n ∈ slots, v = naturalValue i n

private theorem bodyClean {r : SWRLRule} {a : SWRLAtom}
    (ha : a ∈ r.body) (hn : a.isBuiltin = false) :
    a ∈ r.body.filter (fun a => !a.isBuiltin) :=
  List.mem_filter.mpr ⟨ha, by simp [hn]⟩

private theorem dataSubject_named {r : SWRLRule} {p : IRI} {a : IArg} {d : DArg}
    (σ : IRI → i.Object)
    (env : ∀ v ∈ r.iVars, ∃ n ∈ names, σ v = i.individuals (.named n))
    (ha : .dataPropertyAtom p a d ∈ r.body ∨ .dataPropertyAtom p a d ∈ r.head)
    (harg : supportedIndividual names a = true) :
    ∃ n ∈ names, evalIArg i σ a = i.individuals (.named n) := by
  cases a with
  | var v =>
    apply env v
    apply List.mem_eraseDups.mpr
    rcases ha with hb | hh
    · exact List.mem_append_left _ (List.mem_eraseDups.mpr
        (List.mem_flatMap.mpr ⟨_, hb, by simp [SWRLAtom.iVars, IArg.vars]⟩))
    · exact List.mem_append_right _ (List.mem_eraseDups.mpr
        (List.mem_flatMap.mpr ⟨_, hh, by simp [SWRLAtom.iVars, IArg.vars]⟩))
  | ind a =>
    cases a with
    | named n => exact ⟨n, List.contains_iff_mem.mp harg, rfl⟩
    | anonymous _ _ => contradiction

private theorem dataVar_head_mem {r : SWRLRule} {p : IRI} {a : IArg} {v : IRI}
    (h : .dataPropertyAtom p a (.var v) ∈ r.head) : v ∈ r.headDVars :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_, h, by simp [SWRLAtom.dVars, DArg.vars]⟩)

private theorem source_here {r : SWRLRule} {p : IRI} {a : IArg} {v : IRI}
    (h : .dataPropertyAtom p a (.var v) ∈ r.body) : hasBodySource r v = true :=
  List.any_eq_true.mpr ⟨_, h, by simp⟩

private theorem namedEdge_preimage (c : NamedCompaction i names anchor slots)
    (budget : RuleSlots i names props slots) {p a : IRI} (hp : p ∈ props) (ha : a ∈ names)
    {v : i.Data} (edge : c.transport.interpretation.dataProperties p
      (i.individuals (.named a)) v) :
    ∃ n ∈ slots, i.dataProperties p (i.individuals (.named a)) (naturalValue i n) ∧
      v = naturalValue i (compact anchor slots n) := by
  obtain ⟨w, hw, he⟩ := edge
  obtain ⟨n, hn, rfl⟩ := budget.2 p hp a ha w hw
  have hm := c.mapNamed ha n hn
  rw [DataTransport.Transport.mapValue, ite_eq_right (budget.1 p hp), hm] at he
  exact ⟨n, hn, hw, he.symm⟩

private theorem reflectPlain (c : NamedCompaction i names anchor slots)
    (budget : RuleSlots i names props slots) {r : SWRLRule}
    (σ : IRI → i.Object) (δ : IRI → i.Data) (n : IRI → Nat)
    (env : ∀ v ∈ r.iVars, ∃ a ∈ names, σ v = i.individuals (.named a))
    (lifted : ∀ v, hasBodySource r v = true →
      n v ∈ slots ∧ δ v = naturalValue i (compact anchor slots (n v)))
    {a : SWRLAtom} (ha : a ∈ r.body) (hc : checkPlainAtom names props anchor a = true)
    (h : atomHolds realBuiltinSem c.transport.interpretation σ δ a) :
    atomHolds realBuiltinSem i σ (naturalValue i ∘ n) a := by
  cases a with
  | classAtom cls a => exact (c.transport.classHolds_iff
      (checkClass_sound c (Bool.and_eq_true_iff.mp hc).1) (evalIArg i σ a)).mp h
  | objectPropertyAtom _ _ _ | sameIndividualAtom _ _ | differentIndividualsAtom _ _ => exact h
  | dataRangeAtom _ _ | builtinAtom _ _ => contradiction
  | dataPropertyAtom p a arg =>
    cases arg with
    | lit l => exact (c.transport.dataValue_iff
        (c.literalCompatible p l (protectedLiteral_sound i (Bool.and_eq_true_iff.mp hc).1))
        (evalIArg i σ a)).mp h
    | var v =>
      obtain ⟨hprop, harg⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨subj, hs, he⟩ := dataSubject_named σ env (.inl ha) harg
      change c.transport.interpretation.dataProperties p (evalIArg i σ a) (δ v) at h
      change i.dataProperties p (evalIArg i σ a) (naturalValue i (n v))
      rw [he] at h ⊢
      obtain ⟨m, hm, hedge, hva⟩ := namedEdge_preimage c budget (List.contains_iff_mem.mp hprop) hs h
      obtain ⟨hn, hvb⟩ := lifted v (source_here ha)
      have eq := (compact_eq_iff hm hn).mp (naturalValue_injective i (hva.symm.trans hvb))
      exact eq ▸ hedge

private theorem transportPlain (c : NamedCompaction i names anchor slots)
    (budget : RuleSlots i names props slots) {r : SWRLRule}
    (σ : IRI → i.Object) (δ : IRI → i.Data) (n : IRI → Nat)
    (env : ∀ v ∈ r.iVars, ∃ a ∈ names, σ v = i.individuals (.named a))
    (agrees : ∀ v ∈ r.headDVars, δ v = naturalValue i (compact anchor slots (n v)))
    {a : SWRLAtom} (ha : a ∈ r.head) (hc : checkPlainAtom names props anchor a = true)
    (h : atomHolds realBuiltinSem i σ (naturalValue i ∘ n) a) :
    atomHolds realBuiltinSem c.transport.interpretation σ δ a := by
  cases a with
  | classAtom cls a => exact (c.transport.classHolds_iff
      (checkClass_sound c (Bool.and_eq_true_iff.mp hc).1) (evalIArg i σ a)).mpr h
  | objectPropertyAtom _ _ _ | sameIndividualAtom _ _ | differentIndividualsAtom _ _ => exact h
  | dataRangeAtom _ _ | builtinAtom _ _ => contradiction
  | dataPropertyAtom p a arg =>
    cases arg with
    | lit l => exact (c.transport.dataValue_iff
        (c.literalCompatible p l (protectedLiteral_sound i (Bool.and_eq_true_iff.mp hc).1))
        (evalIArg i σ a)).mpr h
    | var v =>
      obtain ⟨hprop, harg⟩ := Bool.and_eq_true_iff.mp hc
      have hp := List.contains_iff_mem.mp hprop
      obtain ⟨subj, hs, he⟩ := dataSubject_named σ env (.inr ha) harg
      change i.dataProperties p (evalIArg i σ a) (naturalValue i (n v)) at h
      change c.transport.interpretation.dataProperties p (evalIArg i σ a) (δ v)
      rw [he] at h ⊢
      obtain ⟨m, hm, hnm⟩ := budget.2 p hp subj hs _ h
      have eq := naturalValue_injective i hnm
      have hn : n v ∈ slots := eq.symm ▸ hm
      refine ⟨_, h, ?_⟩
      change c.transport.mapValue p (i.individuals (.named subj)) (naturalValue i (n v)) = δ v
      rw [DataTransport.Transport.mapValue, ite_eq_right (budget.1 p hp),
        c.mapNamed hs _ hn, agrees _ (dataVar_head_mem ha)]

private theorem baseAssignment (c : NamedCompaction i names anchor slots)
    (budget : RuleSlots i names props slots) {r : SWRLRule}
    (σ : IRI → i.Object) (δ : IRI → i.Data)
    (env : ∀ v ∈ r.iVars, ∃ a ∈ names, σ v = i.individuals (.named a))
    (clean : (r.body.filter fun a => !a.isBuiltin).all (checkPlainAtom names props anchor) = true)
    (holds : ∀ a ∈ r.body, atomHolds realBuiltinSem c.transport.interpretation σ δ a) :
    ∃ n : IRI → Nat, ∀ v, hasBodySource r v = true →
      n v ∈ slots ∧ δ v = naturalValue i (compact anchor slots (n v)) := by
  classical
  have hn (v : IRI) (hv : hasBodySource r v = true) :
      ∃ m ∈ slots, δ v = naturalValue i (compact anchor slots m) := by
    obtain ⟨p, a, ha⟩ := hasBodySource_sound hv
    have checked := List.all_eq_true.mp clean _ (bodyClean ha rfl)
    obtain ⟨hp, hi⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨subj, hs, he⟩ := dataSubject_named σ env (.inl ha) hi
    have edge := holds _ ha
    change c.transport.interpretation.dataProperties p (evalIArg i σ a) (δ v) at edge
    rw [he] at edge
    obtain ⟨m, hm, _, heq⟩ := namedEdge_preimage c budget (List.contains_iff_mem.mp hp) hs edge
    exact ⟨m, hm, heq⟩
  refine ⟨fun v => if h : hasBodySource r v = true then Classical.choose (hn v h) else 0, ?_⟩
  intro v hv
  simpa only [dite_eq_left hv] using Classical.choose_spec (hn v hv)

private theorem successorAtoms_none {r : SWRLRule} (h : successorAtoms r = some none) :
    r.body.filter SWRLAtom.isBuiltin = [] := by
  unfold successorAtoms at h
  split at h
  case h_1 xs he => exact he
  case h_2 => split at h <;> simp at h
  case h_3 => simp at h

private theorem liftRuleAssignment (c : NamedCompaction i names anchor slots)
    {r : SWRLRule} {step : Option SuccessorAtom} (stepCheck : successorAtoms r = some step)
    (σ : IRI → i.Object) (δ : IRI → i.Data) (base : IRI → Nat)
    (lifted : ∀ v, hasBodySource r v = true →
      base v ∈ slots ∧ δ v = naturalValue i (compact anchor slots (base v)))
    (headCheck : r.headDVars.all (fun v => hasBodySource r v || step.any (·.output == v)) = true)
    (body : ∀ a ∈ r.body, atomHolds realBuiltinSem c.transport.interpretation σ δ a) :
    ∃ n : IRI → Nat,
      (∀ v, hasBodySource r v = true →
        n v ∈ slots ∧ δ v = naturalValue i (compact anchor slots (n v))) ∧
      (∀ v ∈ r.headDVars, δ v = naturalValue i (compact anchor slots (n v))) ∧
      ∀ a ∈ r.body, a.isBuiltin = true → atomHolds realBuiltinSem i σ (naturalValue i ∘ n) a := by
  cases step with
  | none =>
    refine ⟨base, lifted, ?_, ?_⟩
    · intro v hv
      exact (lifted v (by simpa using List.all_eq_true.mp headCheck v hv)).2
    · intro a ha hb
      have hm := List.mem_filter.mpr ⟨ha, hb⟩
      rw [successorAtoms_none stepCheck] at hm
      exact (List.not_mem_nil hm).elim
  | some s =>
    obtain ⟨only, one, input⟩ := successorAtoms_sound stepCheck
    let add := SWRLAtom.builtinAtom (swrlb "add") [.var s.output, .var s.input, .lit s.one]
    have hAdd : add ∈ r.body := by
      have : add ∈ r.body.filter SWRLAtom.isBuiltin := by simp [only, add]
      exact (List.mem_filter.mp this).1
    have hBuiltin := body add hAdd
    obtain ⟨inSlot, inEq⟩ := lifted s.input input
    have unit := oneLiteral_sound i one
    change realBuiltinSem i (swrlb "add") [δ s.output, δ s.input, i.literalValue s.one] at hBuiltin
    have outEq : δ s.output = naturalValue i (compact anchor slots (base s.input) + 1) := by
      rw [inEq, unit] at hBuiltin
      exact (realBuiltinSem_add_nat_succ_iff i _ _).mp hBuiltin
    let n := fun v => if v = s.output ∧ hasBodySource r v = false then base s.input + 1 else base v
    have sourceEq (v : IRI) (hv : hasBodySource r v = true) : n v = base v := by
      simp [n, hv]
    have stepEq : n s.output = n s.input + 1 := by
      rw [sourceEq s.input input]
      by_cases bound : hasBodySource r s.output = true
      · rw [sourceEq s.output bound]
        obtain ⟨outSlot, hm⟩ := lifted s.output bound
        exact (compact_succ_iff inSlot outSlot).mp (naturalValue_injective i (hm.symm.trans outEq))
      · have hf : hasBodySource r s.output = false := Bool.eq_false_iff.mpr bound
        simp [n, hf]
    refine ⟨n, ?_, ?_, ?_⟩
    · intro v hv
      simpa only [sourceEq v hv] using lifted v hv
    · intro v hv
      have b := List.all_eq_true.mp headCheck v hv
      rcases Bool.or_eq_true_iff.mp b with hs | hs
      · simpa only [sourceEq v hs] using (lifted v hs).2
      · have he : s.output = v := beq_iff_eq.mp hs
        subst v
        rw [stepEq, sourceEq s.input input, compact_adjacent inSlot]
        exact outEq
    · intro a ha hb
      have hm := List.mem_filter.mpr ⟨ha, hb⟩
      rw [only] at hm
      have he := List.mem_singleton.mp hm
      rw [he]
      change realBuiltinSem i (swrlb "add")
        [naturalValue i (n s.output), naturalValue i (n s.input), i.literalValue s.one]
      rw [unit, stepEq]
      exact (realBuiltinSem_add_nat_succ_iff i _ _).mpr rfl

/-- Each admitted rule survives named data compaction. Shared variables use
    the same preimage in every body atom, and a generated successor is
    transported through the original rule head. -/
theorem checkRule_transport (c : NamedCompaction i names anchor slots)
    (ordinary : ∀ p ∈ props, p ≠ topDataProperty)
    (source : ∀ p ∈ props, ∀ a ∈ names, ∀ v,
      i.dataProperties p (i.individuals (.named a)) v → ∃ n ∈ slots, v = naturalValue i n)
    {r : SWRLRule} (h : checkRule names props anchor r = true)
    (original : satisfiesDLSafeRule realBuiltinSem names i r) :
    satisfiesDLSafeRule realBuiltinSem names c.transport.interpretation r := by
  unfold checkRule at h
  cases stepCheck : successorAtoms r with
  | none => simp [stepCheck] at h
  | some step =>
    rw [stepCheck] at h
    obtain ⟨h, bind⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h, head⟩ := Bool.and_eq_true_iff.mp h
    have clean := (Bool.and_eq_true_iff.mp h).2
    intro σ δ env body a ha
    have budget : RuleSlots i names props slots := ⟨ordinary, source⟩
    obtain ⟨base, hbase⟩ := baseAssignment c budget σ δ env clean body
    obtain ⟨n, lifted, agrees, builtins⟩ := liftRuleAssignment c stepCheck σ δ base hbase bind body
    have oldBody (b : SWRLAtom) (hb : b ∈ r.body) :
        atomHolds realBuiltinSem i σ (naturalValue i ∘ n) b := by
      cases bi : b.isBuiltin with
      | true => exact builtins b hb bi
      | false =>
        exact reflectPlain c budget σ δ n env lifted hb
          (List.all_eq_true.mp clean b (bodyClean hb bi)) (body b hb)
    exact transportPlain c budget σ δ n env agrees ha (List.all_eq_true.mp head a ha)
      (original σ (naturalValue i ∘ n) env oldBody a ha)

end Rules

/-- Include the properties observed by integer range axioms and those used
    with data variables in rules. Constant-only assertions can remain on
    other properties, provided the literal is protected by the model map. -/
def boundedProperties (o : Ontology) (rules : List SWRLRule) : List IRI :=
  (numericRangeProperties o ++ rules.flatMap fun r =>
    (r.body ++ r.head).filterMap fun
      | .dataPropertyAtom p _ (.var _) => some p
      | _ => none).eraseDups

def chooseAnchor (o : Ontology) (rules : List SWRLRule) : Nat :=
  (collectKnownLiterals o rules).foldl (fun n l =>
    match decodeLiteral l with
    | some (.number q) => max n q.num.toNat
    | _ => n) 1

structure BoundedInput where
  properties : List IRI
  anchor : Nat
  limit : Nat
  deriving Repr

/-- Check the syntax and derive the size of the proposed finite grounding
    domain. This is an admission diagnostic until the rule transport and
    exact grounding proofs are connected to classification. -/
def admitInput (o : Ontology) (rules : List SWRLRule) (names : List IRI) :
    Except String BoundedInput :=
  let props := boundedProperties o rules
  let anchor := chooseAnchor o rules
  if !props.all (checkSlot o) then
    .error "a SWRL data property lacks a functional nonnegative integer slot"
  else if !o.all (checkAxiom anchor props) then
    .error "an OWL axiom observes data outside the bounded successor fragment"
  else if !rules.all (checkRule names props anchor) then
    .error "a SWRL rule is outside the bounded successor fragment"
  else .ok ⟨props, anchor, anchor + 2 * (names.length * (slotRepresentatives o props).length)⟩

theorem admitInput_checks {o : Ontology} {rules : List SWRLRule} {names : List IRI}
    {plan : BoundedInput} (h : admitInput o rules names = .ok plan) :
    checkOntology o plan.anchor plan.properties = true ∧
    rules.all (checkRule names plan.properties plan.anchor) = true ∧
    plan.limit = plan.anchor + 2 * (names.length * (slotRepresentatives o plan.properties).length) := by
  cases hs : (boundedProperties o rules).all (checkSlot o) <;>
    cases ha : o.all (checkAxiom (chooseAnchor o rules) (boundedProperties o rules)) <;>
    cases hr : rules.all (checkRule names (boundedProperties o rules) (chooseAnchor o rules)) <;>
    simp [admitInput, hs, ha, hr] at h
  subst plan
  exact ⟨Bool.and_eq_true_iff.mpr ⟨hs, ha⟩, hr, rfl⟩

theorem admitInput_model_bound {i : Interpretation realDatatypeMap}
    {o : Ontology} {rules : List SWRLRule} {names : List IRI} {plan : BoundedInput}
    (h : admitInput o rules names = .ok plan) (ho : satisfies i o) :
    ∃ slots : List Nat, slots.length ≤ names.length * (slotRepresentatives o plan.properties).length ∧
      ∃ c : NamedCompaction i names plan.anchor slots,
        satisfies c.transport.interpretation o ∧
        (∀ p ∈ plan.properties, ∀ a ∈ names, ∀ v,
          c.transport.interpretation.dataProperties p (i.individuals (.named a)) v →
            ∃ n ≤ plan.limit, v = naturalValue i n) := by
  obtain ⟨hc, _, hl⟩ := admitInput_checks h
  rw [hl]
  exact checkOntology_sound names ho hc

private def numeral (n : Nat) : Literal := ⟨toString n, xsd "integer"⟩

def BoundedInput.literals (plan : BoundedInput) : List Literal :=
  (List.range (plan.limit + 1)).map numeral

/-- Check the actual lexical encodings used to build the finite OWL range. -/
def BoundedInput.checkLiterals (plan : BoundedInput) : Bool :=
  (List.range (plan.limit + 1)).all fun n =>
    decide (decodeLiteral (numeral n) = some (.number (Rat.ofInt n)))

theorem BoundedInput.literalCoverage (plan : BoundedInput) (h : plan.checkLiterals = true)
    (i : Interpretation realDatatypeMap) (n : Nat) (hn : n ≤ plan.limit) :
    ∃ l ∈ plan.literals, i.literalValue l = naturalValue i n := by
  have hm : n ∈ List.range (plan.limit + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hn)
  have hd : decodeLiteral (numeral n) = some (.number (Rat.ofInt n)) :=
    of_decide_eq_true (List.all_eq_true.mp h n hm)
  exact ⟨numeral n, List.mem_map_of_mem hm,
    i.lexicalAgreement (numeral n) _ (by simp [realDatatypeMap, hd])⟩

def BoundedInput.owlExtension (plan : BoundedInput) (names : List IRI) : Ontology :=
  namedRangeAxioms names plan.properties plan.literals

/-- An admitted ontology has a model exactly when it has one with the
    generated ranges at the named rule subjects. Preservation of the SWRL
    rules themselves is a separate obligation before using this reduction
    on an ontology with rules. -/
theorem admitInput_bounded_owl_sat_iff {o : Ontology} {rules : List SWRLRule}
    {names : List IRI} {plan : BoundedInput}
    (h : admitInput o rules names = .ok plan) (hl : plan.checkLiterals = true) :
    Satisfiable realDatatypeMap (o ++ plan.owlExtension names) ↔
      Satisfiable realDatatypeMap o := by
  constructor
  · rintro ⟨i, assign, model⟩
    exact ⟨i, assign, fun ax hm => model ax (List.mem_append_left _ hm)⟩
  · rintro ⟨i, assign, model⟩
    let j := i.withAnonymous assign
    obtain ⟨slots, _, c, hOWL, hbound⟩ := admitInput_model_bound h (i := j) model
    have bounded : satisfies c.transport.interpretation (plan.owlExtension names) := by
      apply (namedRangeAxioms_holds_iff _ _ _ _).mpr
      intro p hp a ha v hv
      obtain ⟨n, hn, he⟩ := hbound p hp a ha v hv
      obtain ⟨l, hm, hden⟩ := plan.literalCoverage hl j n hn
      exact ⟨l, hm, hden.trans he.symm⟩
    exact ⟨c.transport.interpretation, satisfies_models fun ax membership =>
      (List.mem_append.mp membership).elim (hOWL ax) (bounded ax)⟩

private theorem directModelWithRules (j : Interpretation realDatatypeMap) {o : Ontology}
    {names : List IRI} {rules : List SWRLRule}
    (ho : satisfies j o) (hr : ∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem names j r) :
    modelsWithRules realBuiltinSem names j o rules := by
  let assign := fun doc key => j.individuals (.anonymous doc key)
  have same : j.withAnonymous assign = j := by
    cases j
    simp [assign, Interpretation.withAnonymous]
    funext a
    cases a <;> rfl
  exact ⟨assign, same.symm ▸ ho, same.symm ▸ hr⟩

private theorem compactRuleModel {j : Interpretation realDatatypeMap} {o : Ontology}
    {rules : List SWRLRule}
    {names : List IRI} {plan : BoundedInput}
    (h : admitInput o rules names = .ok plan) (hl : plan.checkLiterals = true)
    (model : satisfies j o)
    (rulesHold : ∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem names j r) :
    ∃ slots, ∃ c : NamedCompaction j names plan.anchor slots,
      satisfies c.transport.interpretation (o ++ plan.owlExtension names) ∧
      ∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem names c.transport.interpretation r := by
  obtain ⟨checked, allRules, limit⟩ := admitInput_checks h
  obtain ⟨goodSlots, goodAxioms⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨slots, slotsBound, source⟩ := extractCoveredSlots (i := j) model names plan.properties goodSlots
  obtain ⟨c⟩ := exists_named_compaction j names plan.anchor slots
  have ordinary (p : IRI) (hp : p ∈ plan.properties) : p ≠ topDataProperty :=
    (checkSlot_sound (i := j) model (List.all_eq_true.mp goodSlots p hp)).1
  have hTop : topDataProperty ∉ plan.properties := fun hm => ordinary _ hm rfl
  have cover (n : Nat) (hn : n ≤ plan.anchor + 2 * slots.length) :
      ∃ l ∈ plan.literals, j.literalValue l = naturalValue j n :=
    plan.literalCoverage hl j n (by omega)
  have compat (ax : Axiom) (ha : ax ∈ o) : c.transport.axiomCompatible ax :=
    checkAxiom_sound c source (List.all_eq_true.mp goodAxioms ax ha)
  refine ⟨slots, c, c.satisfies_bounded_extension model compat plan.properties hTop
    plan.literals cover source, ?_⟩
  intro r hr
  exact checkRule_transport c ordinary source (List.all_eq_true.mp allRules r hr) (rulesHold r hr)

/-- The nominal range restriction preserves satisfiability of the original
    OWL ontology together with all admitted SWRL rules. -/
theorem admitInput_bounded_swrl_sat_iff {o : Ontology} {rules : List SWRLRule}
    {names : List IRI} {plan : BoundedInput}
    (h : admitInput o rules names = .ok plan) (hl : plan.checkLiterals = true) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem names (o ++ plan.owlExtension names) rules ↔
      SatisfiableWithRules realDatatypeMap realBuiltinSem names o rules := by
  constructor
  · rintro ⟨i, assign, model, rulesHold⟩
    exact ⟨i, assign, (fun ax hm => model ax (List.mem_append_left _ hm)), rulesHold⟩
  · rintro ⟨i, assign, model, rulesHold⟩
    obtain ⟨_, c, m, mr⟩ := compactRuleModel h hl (j := i.withAnonymous assign) model rulesHold
    exact ⟨c.transport.interpretation, directModelWithRules _ m mr⟩

/-! ### Exact finite grounding -/

private abbrev NatEnv := List (IRI × Nat)

private def natAssignments (values : List Nat) : List IRI → List NatEnv
  | [] => [[]]
  | v :: vs =>
    let rest := natAssignments values vs
    values.flatMap fun n => rest.map fun env => (v, n) :: env

private theorem assignment_bound {values : List Nat} {vs : List IRI} {e : NatEnv}
    (he : e ∈ natAssignments values vs) :
    ∀ {v n}, e.lookup v = some n → n ∈ values := by
  induction vs generalizing e with
  | nil =>
    have : e = [] := List.mem_singleton.mp he
    subst e
    simp
  | cons w vs ih =>
    obtain ⟨m, hm, hrest⟩ := List.mem_flatMap.mp he
    obtain ⟨rest, hr, rfl⟩ := List.mem_map.mp hrest
    intro v n h
    by_cases ev : v = w
    · subst v
      simp [List.lookup] at h
      exact h ▸ hm
    · exact ih hr (by simpa [List.lookup, beq_false_of_ne ev] using h)

private theorem assignment_complete {values : List Nat} {vs : List IRI} (f : IRI → Nat)
    (hf : ∀ v ∈ vs, f v ∈ values) :
    ∃ e ∈ natAssignments values vs, ∀ v ∈ vs, e.lookup v = some (f v) := by
  induction vs with
  | nil => exact ⟨[], by simp [natAssignments], by simp⟩
  | cons w vs ih =>
    obtain ⟨e, he, hl⟩ := ih fun v hv => hf v (List.mem_cons_of_mem _ hv)
    refine ⟨(w, f w) :: e, List.mem_flatMap.mpr
      ⟨_, hf _ (List.mem_cons_self ..), List.mem_map_of_mem he⟩, ?_⟩
    intro v hv
    by_cases ev : v = w
    · subst v
      simp [List.lookup]
    · have hm := (List.mem_cons.mp hv).resolve_left ev
      simpa [List.lookup, beq_false_of_ne ev] using hl v hm

private def literalEnv (e : NatEnv) : List (IRI × Literal) :=
  e.map fun (v, n) => (v, numeral n)

private theorem lookup_literalEnv {e : NatEnv} {v : IRI} {n : Nat}
    (h : e.lookup v = some n) : (literalEnv e).lookup v = some (numeral n) := by
  induction e with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨w, m⟩ := pair
    by_cases ev : v = w
    · subst v
      simp [List.lookup] at h
      simp [literalEnv, h]
    · simp [literalEnv, List.lookup, beq_false_of_ne ev]
      apply ih
      simpa [List.lookup, beq_false_of_ne ev] using h

private theorem numeral_denotes {i : Interpretation realDatatypeMap} {limit n : Nat}
    (checked : (BoundedInput.mk [] 0 limit).checkLiterals = true) (h : n ≤ limit) :
    i.literalValue (numeral n) = naturalValue i n := by
  have hm := List.mem_range.mpr (Nat.lt_succ_of_le h)
  have hd : decodeLiteral (numeral n) = some (.number (Rat.ofInt n)) :=
    of_decide_eq_true (List.all_eq_true.mp checked n hm)
  exact i.lexicalAgreement _ _ (by simp [realDatatypeMap, hd])

private def acceptsAssignment (step : Option SuccessorAtom) (e : NatEnv) : Bool :=
  match step with
  | none => true
  | some s =>
    match e.lookup s.output, e.lookup s.input with
    | some a, some b => a == b + 1
    | _, _ => false

private theorem acceptsAssignment_sound {s : SuccessorAtom} {e : NatEnv}
    (h : acceptsAssignment (some s) e = true) :
    ∃ n, e.lookup s.input = some n ∧ e.lookup s.output = some (n + 1) := by
  cases hi : e.lookup s.input <;> cases ho : e.lookup s.output <;>
    simp [acceptsAssignment, hi, ho, beq_iff_eq] at h
  exact ⟨_, rfl, congrArg some h⟩

private def dataInstance (r : SWRLRule) (e : NatEnv) : SWRLRule :=
  (⟨r.body.filter fun a => !a.isBuiltin, r.head⟩ : SWRLRule).subst [] (literalEnv e)

private theorem subst_iVars (a : SWRLAtom) (e : List (IRI × Literal)) :
    (a.subst [] e).iVars = a.iVars := by
  have idArg (x : IArg) : x.subst [] = x := by cases x <;> rfl
  cases a <;> simp [SWRLAtom.subst, SWRLAtom.iVars, idArg]

private theorem instance_iVars {r : SWRLRule} (e : NatEnv) (v : IRI) :
    v ∈ (dataInstance r e).iVars ↔ v ∈ r.iVars := by
  simp only [dataInstance, SWRLRule.subst, SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars,
    List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map]
  apply or_congr ?_ ?_
  · constructor
    · rintro ⟨_, ⟨a, hm, rfl⟩, hv⟩
      exact ⟨a, (List.mem_filter.mp hm).1, by simpa [subst_iVars] using hv⟩
    · rintro ⟨a, ha, hv⟩
      have hb : a.isBuiltin = false := by
        cases a <;> try rfl
        contradiction
      exact ⟨_, ⟨a, bodyClean ha hb, rfl⟩, by simpa [subst_iVars] using hv⟩
  · constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hv⟩
      exact ⟨a, ha, by simpa [subst_iVars] using hv⟩
    · rintro ⟨a, ha, hv⟩
      exact ⟨_, ⟨a, ha, rfl⟩, by simpa [subst_iVars] using hv⟩

private theorem dataSubst_holds (i : Interpretation realDatatypeMap)
    (σ : IRI → i.Object) (δ : IRI → i.Data) (e : NatEnv) (a : SWRLAtom) :
    atomHolds realBuiltinSem i σ δ (a.subst [] (literalEnv e)) ↔
      atomHolds realBuiltinSem i σ (applyEnvD i (literalEnv e) δ) a :=
  atomHolds_subst_iff realBuiltinSem i [] (literalEnv e) σ δ a

private theorem instantiates_builtin {i : Interpretation realDatatypeMap}
    {r : SWRLRule} {step : Option SuccessorAtom} {limit : Nat} {e : NatEnv}
    (hs : successorAtoms r = some step)
    (lits : (BoundedInput.mk [] 0 (limit + 1)).checkLiterals = true)
    (he : e ∈ natAssignments (List.range (limit + 2)) r.dVars)
    (ok : acceptsAssignment step e = true)
    (σ : IRI → i.Object) (δ : IRI → i.Data) {a : SWRLAtom}
    (ha : a ∈ r.body) (hb : a.isBuiltin = true) :
    atomHolds realBuiltinSem i σ (applyEnvD i (literalEnv e) δ) a := by
  have hm := List.mem_filter.mpr ⟨ha, hb⟩
  cases step with
  | none =>
    rw [successorAtoms_none hs] at hm
    exact (List.not_mem_nil hm).elim
  | some s =>
    obtain ⟨only, one, _⟩ := successorAtoms_sound hs
    obtain ⟨n, hin, hout⟩ := acceptsAssignment_sound ok
    rw [only] at hm
    rw [List.mem_singleton.mp hm]
    change realBuiltinSem i (swrlb "add")
      [applyEnvD i (literalEnv e) δ s.output, applyEnvD i (literalEnv e) δ s.input,
        i.literalValue s.one]
    have inBound := List.mem_range.mp (assignment_bound he hin)
    have outBound := List.mem_range.mp (assignment_bound he hout)
    simp only [applyEnvD, lookup_literalEnv hout, lookup_literalEnv hin]
    rw [numeral_denotes lits (by omega : n ≤ limit + 1),
      numeral_denotes lits (by omega : n + 1 ≤ limit + 1), oneLiteral_sound i one]
    exact (realBuiltinSem_add_nat_succ_iff i _ _).mpr rfl

private theorem rule_implies_instance {i : Interpretation realDatatypeMap}
    {names : List IRI} {r : SWRLRule} {step : Option SuccessorAtom} {limit : Nat} {e : NatEnv}
    (hs : successorAtoms r = some step)
    (lits : (BoundedInput.mk [] 0 (limit + 1)).checkLiterals = true)
    (he : e ∈ natAssignments (List.range (limit + 2)) r.dVars)
    (ok : acceptsAssignment step e = true)
    (rule : satisfiesDLSafeRule realBuiltinSem names i r) :
    satisfiesDLSafeRule realBuiltinSem names i (dataInstance r e) := by
  intro σ δ env body a ha
  obtain ⟨a₀, hm, rfl⟩ := List.mem_map.mp ha
  apply (dataSubst_holds i σ δ e a₀).mpr
  apply rule σ (applyEnvD i (literalEnv e) δ) (fun v hv => env v ((instance_iVars e v).mpr hv))
    _ a₀ hm
  intro b hb
  cases bi : b.isBuiltin with
  | true => exact instantiates_builtin hs lits he ok σ δ hb bi
  | false =>
    exact (dataSubst_holds i σ δ e b).mp (body _ (List.mem_map_of_mem (bodyClean hb bi)))

private theorem ruleVar_mem {r : SWRLRule} {a : SWRLAtom} {v : IRI}
    (ha : a ∈ r.body ∨ a ∈ r.head) (hv : v ∈ a.dVars) : v ∈ r.dVars := by
  apply List.mem_eraseDups.mpr
  rcases ha with h | h
  · exact List.mem_append_left _ (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨a, h, hv⟩))
  · exact List.mem_append_right _ (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨a, h, hv⟩))

private theorem bodyVariable_source {names props : List IRI} {anchor : Nat}
    {r : SWRLRule} {step : Option SuccessorAtom}
    (hs : successorAtoms r = some step)
    (clean : (r.body.filter fun a => !a.isBuiltin).all (checkPlainAtom names props anchor) = true)
    (bind : r.headDVars.all (fun v => hasBodySource r v || step.any (·.output == v)) = true)
    {v : IRI} (hv : v ∈ r.dVars) :
    hasBodySource r v = true ∨ ∃ s, step = some s ∧ s.output = v := by
  rcases List.mem_append.mp (List.mem_eraseDups.mp hv) with hb | hh
  · obtain ⟨a, ha, hv⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hb)
    cases bi : a.isBuiltin with
    | false =>
      have checked := List.all_eq_true.mp clean a (bodyClean ha bi)
      cases a <;> try contradiction
      case dataPropertyAtom p a d =>
        cases d with
        | lit _ => contradiction
        | var w =>
          have he : v = w := List.mem_singleton.mp hv
          subst w
          exact .inl (source_here ha)
    | true =>
      have hm := List.mem_filter.mpr ⟨ha, bi⟩
      cases step with
      | none => rw [successorAtoms_none hs] at hm; exact (List.not_mem_nil hm).elim
      | some s =>
        obtain ⟨only, _, source⟩ := successorAtoms_sound hs
        rw [only] at hm
        rw [List.mem_singleton.mp hm] at hv
        have alternatives : v = s.output ∨ v = s.input := by
          simpa [SWRLAtom.dVars, DArg.vars] using hv
        rcases alternatives with h | h
        · exact .inr ⟨s, rfl, h.symm⟩
        · exact .inl (h ▸ source)
  · have test := List.all_eq_true.mp bind v hh
    rcases Bool.or_eq_true_iff.mp test with h | h
    · exact .inl h
    · cases step with
      | none => contradiction
      | some s => exact .inr ⟨s, rfl, beq_iff_eq.mp h⟩

private def InRange (i : Interpretation realDatatypeMap) (names : List IRI)
    (plan : BoundedInput) : Prop :=
  ∀ p ∈ plan.properties, ∀ a ∈ names, ∀ v,
    i.dataProperties p (i.individuals (.named a)) v →
      ∃ n ≤ plan.limit, v = naturalValue i n

private theorem activeValue {i : Interpretation realDatatypeMap} {names : List IRI}
    {plan : BoundedInput} {r : SWRLRule}
    (range : InRange i names plan)
    (σ : IRI → i.Object) (δ : IRI → i.Data)
    (env : ∀ v ∈ r.iVars, ∃ a ∈ names, σ v = i.individuals (.named a))
    (clean : (r.body.filter fun a => !a.isBuiltin).all
      (checkPlainAtom names plan.properties plan.anchor) = true)
    (body : ∀ a ∈ r.body, atomHolds realBuiltinSem i σ δ a)
    {v : IRI} (hv : hasBodySource r v = true) :
    ∃ n ≤ plan.limit, δ v = naturalValue i n := by
  obtain ⟨p, a, ha⟩ := hasBodySource_sound hv
  obtain ⟨hp, hi⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp clean _ (bodyClean ha rfl))
  obtain ⟨subj, hm, he⟩ := dataSubject_named σ env (.inl ha) hi
  have edge := body _ ha
  change i.dataProperties p (evalIArg i σ a) (δ v) at edge
  rw [he] at edge
  exact range p (List.contains_iff_mem.mp hp) subj hm _ edge

private theorem activeSuccessor {i : Interpretation realDatatypeMap} {r : SWRLRule}
    {s : SuccessorAtom} (hs : successorAtoms r = some (some s))
    (σ : IRI → i.Object) (δ : IRI → i.Data)
    (body : ∀ a ∈ r.body, atomHolds realBuiltinSem i σ δ a)
    {n : Nat} (hin : δ s.input = naturalValue i n) :
    δ s.output = naturalValue i (n + 1) := by
  obtain ⟨only, one, _⟩ := successorAtoms_sound hs
  have hMem : .builtinAtom (swrlb "add") [.var s.output, .var s.input, .lit s.one] ∈
      r.body.filter SWRLAtom.isBuiltin := by simp [only]
  have h := body _ (List.mem_filter.mp hMem).1
  change realBuiltinSem i (swrlb "add") [δ s.output, δ s.input, i.literalValue s.one] at h
  rw [hin, oneLiteral_sound i one] at h
  exact (realBuiltinSem_add_nat_succ_iff i _ _).mp h

private def instances (plan : BoundedInput) (r : SWRLRule) (step : Option SuccessorAtom) :
    List SWRLRule :=
  ((natAssignments (List.range (plan.limit + 2)) r.dVars).filter (acceptsAssignment step)).map
    (dataInstance r)

private theorem instances_complete {i : Interpretation realDatatypeMap}
    {names : List IRI} {plan : BoundedInput} {r : SWRLRule} {step : Option SuccessorAtom}
    (hs : successorAtoms r = some step)
    (lits : (BoundedInput.mk [] 0 (plan.limit + 1)).checkLiterals = true)
    (clean : (r.body.filter fun a => !a.isBuiltin).all
      (checkPlainAtom names plan.properties plan.anchor) = true)
    (bind : r.headDVars.all (fun v => hasBodySource r v || step.any (·.output == v)) = true)
    (range : InRange i names plan)
    (all : ∀ a ∈ instances plan r step, satisfiesDLSafeRule realBuiltinSem names i a) :
    satisfiesDLSafeRule realBuiltinSem names i r := by
  classical
  intro σ δ env body a ha
  have values (v : IRI) (hv : v ∈ r.dVars) : ∃ n ≤ plan.limit + 1, δ v = naturalValue i n := by
    rcases bodyVariable_source hs clean bind hv with source | ⟨s, hstep, hOut⟩
    · obtain ⟨n, hn, he⟩ := activeValue range σ δ env clean body source
      exact ⟨n, by omega, he⟩
    · have source := (successorAtoms_sound (hstep ▸ hs)).2.2
      obtain ⟨n, hn, he⟩ := activeValue range σ δ env clean body source
      exact ⟨n + 1, by omega, hOut ▸ activeSuccessor (hstep ▸ hs) σ δ body he⟩
  let num := fun v => if h : v ∈ r.dVars then Classical.choose (values v h) else 0
  have num_spec (v : IRI) (hv : v ∈ r.dVars) :
      num v ≤ plan.limit + 1 ∧ δ v = naturalValue i (num v) := by
    simpa only [num, dite_eq_left hv] using Classical.choose_spec (values v hv)
  obtain ⟨e, he, lookup⟩ := assignment_complete num (fun v hv =>
    List.mem_range.mpr (Nat.lt_succ_of_le (num_spec v hv).1))
  have accepts : acceptsAssignment step e = true := by
    cases step with
    | none => rfl
    | some s =>
      have only := (successorAtoms_sound hs).1
      have hMem : .builtinAtom (swrlb "add") [.var s.output, .var s.input, .lit s.one] ∈
          r.body.filter SWRLAtom.isBuiltin := by simp [only]
      have bodyMem := (List.mem_filter.mp hMem).1
      have hi : s.input ∈ r.dVars := ruleVar_mem (.inl bodyMem)
        (by simp [SWRLAtom.dVars, DArg.vars])
      have ho : s.output ∈ r.dVars := ruleVar_mem (.inl bodyMem)
        (by simp [SWRLAtom.dVars, DArg.vars])
      have hout := activeSuccessor hs σ δ body (num_spec _ hi).2
      have eq := naturalValue_injective i ((num_spec _ ho).2.symm.trans hout)
      simp [acceptsAssignment, lookup _ hi, lookup _ ho, eq]
  have agrees (v : IRI) (hv : v ∈ r.dVars) : applyEnvD i (literalEnv e) δ v = δ v := by
    simp only [applyEnvD, lookup_literalEnv (lookup v hv)]
    exact (numeral_denotes lits (num_spec v hv).1).trans (num_spec v hv).2.symm
  have instanceMem : dataInstance r e ∈ instances plan r step :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨he, accepts⟩)
  have instBody : ∀ b ∈ (dataInstance r e).body, atomHolds realBuiltinSem i σ δ b := by
    intro b hb
    obtain ⟨b₀, hm, rfl⟩ := List.mem_map.mp hb
    have orig := (List.mem_filter.mp hm).1
    apply (dataSubst_holds i σ δ e b₀).mpr
    exact (atomHolds_dVars_congr realBuiltinSem i
      (fun v hv => agrees v (ruleVar_mem (.inl orig) hv))).mpr (body b₀ orig)
  have hh := all _ instanceMem σ δ (fun v hv => env v ((instance_iVars e v).mp hv))
    instBody (a.subst [] (literalEnv e)) (List.mem_map_of_mem ha)
  exact (atomHolds_dVars_congr realBuiltinSem i (fun v hv =>
    agrees v (ruleVar_mem (.inr ha) hv))).mp ((dataSubst_holds i σ δ e a).mp hh)

private def allInstances (plan : BoundedInput) (rules : List SWRLRule) : List SWRLRule :=
  rules.flatMap fun r =>
    match successorAtoms r with
    | none => []
    | some step => instances plan r step

private theorem allInstances_iff {i : Interpretation realDatatypeMap} {names : List IRI}
    {plan : BoundedInput} {rules : List SWRLRule}
    (rulesChecked : rules.all (checkRule names plan.properties plan.anchor) = true)
    (lits : (BoundedInput.mk [] 0 (plan.limit + 1)).checkLiterals = true)
    (range : InRange i names plan) :
    (∀ a ∈ allInstances plan rules, satisfiesDLSafeRule realBuiltinSem names i a) ↔
      ∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem names i r := by
  constructor
  · intro ground r hr
    have check := List.all_eq_true.mp rulesChecked r hr
    unfold checkRule at check
    cases hs : successorAtoms r with
    | none => simp [hs] at check
    | some step =>
      rw [hs] at check
      obtain ⟨plain, bind⟩ := Bool.and_eq_true_iff.mp check
      have clean := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp plain).1).2
      exact instances_complete hs lits clean bind range (fun a ha =>
        ground a (List.mem_flatMap.mpr ⟨r, hr, by simpa [hs] using ha⟩))
  · intro old a ha
    obtain ⟨r, hr, ha⟩ := List.mem_flatMap.mp ha
    cases hs : successorAtoms r with
    | none => simp [hs] at ha
    | some step =>
      simp only [hs] at ha
      obtain ⟨e, hm, rfl⟩ := List.mem_map.mp ha
      obtain ⟨he, ok⟩ := List.mem_filter.mp hm
      exact rule_implies_instance hs lits he ok (old r hr)

private theorem extensionRange {i : Interpretation realDatatypeMap} {names : List IRI}
    {plan : BoundedInput}
    (lits : (BoundedInput.mk [] 0 (plan.limit + 1)).checkLiterals = true)
    (model : satisfies i (plan.owlExtension names)) : InRange i names plan := by
  intro p hp a ha v he
  obtain ⟨l, hl, hval⟩ := (namedRangeAxioms_holds_iff _ _ _ _).mp model p hp a ha v he
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hl
  have bound := Nat.le_of_lt_succ (List.mem_range.mp hn)
  exact ⟨n, bound, hval.symm.trans (numeral_denotes lits (by omega))⟩

/-- Verified classifier input for the finite successor fragment. The table
    includes the successor of the upper endpoint for generated rule heads. -/
def lowerBounded (o : Ontology) (rules : List SWRLRule) (names : List IRI) :
    Option (BoundedInput × Ontology) :=
  match admitInput o rules names with
  | .error _ => none
  | .ok plan =>
    if plan.checkLiterals && (BoundedInput.mk [] 0 (plan.limit + 1)).checkLiterals then
      (groundAllRulesNominalSelf names (allInstances plan rules)).map fun axs =>
        (plan, o ++ plan.owlExtension names ++ axs)
    else none

private theorem lowerBounded_model_iff {o : Ontology} {rules : List SWRLRule} {names : List IRI}
    {plan : BoundedInput} {out : Ontology} (h : lowerBounded o rules names = some (plan, out)) :
    admitInput o rules names = .ok plan ∧ plan.checkLiterals = true ∧
      ∀ i : Interpretation realDatatypeMap,
        satisfies i out ↔ satisfies i (o ++ plan.owlExtension names) ∧
          ∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem names i r := by
  unfold lowerBounded at h
  cases admission : admitInput o rules names with
  | error _ => simp [admission] at h
  | ok p =>
    rw [admission] at h
    dsimp only at h
    split at h
    next valid =>
      have lits := Bool.and_eq_true_iff.mp valid
      obtain ⟨axs, compiled, result⟩ := Option.map_eq_some_iff.mp h
      cases result
      have check := (admitInput_checks admission).2.1
      refine ⟨rfl, lits.1, fun i => ?_⟩
      constructor
      · intro m
        have ext : satisfies i (plan.owlExtension names) := fun ax ha =>
          m ax (List.mem_append_left _ (List.mem_append_right _ ha))
        refine ⟨fun ax ha => m ax (List.mem_append_left _ ha), ?_⟩
        apply (allInstances_iff check lits.2 (extensionRange lits.2 ext)).mp
        exact (groundAllRulesNominalSelf_holds_iff realBuiltinSem compiled).mp fun ax ha =>
          m ax (List.mem_append_right _ ha)
      · rintro ⟨m, mr⟩
        have ext : satisfies i (plan.owlExtension names) := fun ax ha =>
          m ax (List.mem_append_right _ ha)
        have hGround : satisfies i axs := (groundAllRulesNominalSelf_holds_iff realBuiltinSem compiled).mpr
          ((allInstances_iff check lits.2 (extensionRange lits.2 ext)).mpr mr)
        exact fun ax ha => (List.mem_append.mp ha).elim (m ax) (hGround ax)
    next => contradiction

theorem lowerBounded_sat_iff {o : Ontology} {rules : List SWRLRule} {names : List IRI}
    {plan : BoundedInput} {out : Ontology} (h : lowerBounded o rules names = some (plan, out)) :
    Satisfiable realDatatypeMap out ↔
      SatisfiableWithRules realDatatypeMap realBuiltinSem names o rules := by
  obtain ⟨hAdmission, lits, model⟩ := lowerBounded_model_iff h
  apply Iff.trans _ (admitInput_bounded_swrl_sat_iff hAdmission lits)
  constructor
  · rintro ⟨i, a, m⟩
    exact ⟨i, a, (model _).mp m⟩
  · rintro ⟨i, a, m⟩
    exact ⟨i, a, (model _).mpr m⟩

/-- The compiled ontology keeps every axiom of the original. -/
theorem lowerBounded_sub {o : Ontology} {rules : List SWRLRule} {names : List IRI}
    {plan : BoundedInput} {out : Ontology} (h : lowerBounded o rules names = some (plan, out)) :
    ∀ ax ∈ o, ax ∈ out := by
  unfold lowerBounded at h
  split at h
  · cases h
  · split at h
    · obtain ⟨axs, -, result⟩ := Option.map_eq_some_iff.mp h
      cases result
      exact fun ax hax => List.mem_append_left _ (List.mem_append_left _ hax)
    · cases h

/-- Everything the original with its rules entails, the compiled ontology entails, data included. -/
theorem lowerBounded_entails_of {o : Ontology} {rules : List SWRLRule} {names : List IRI}
    {plan : BoundedInput} {out q : Ontology} (h : lowerBounded o rules names = some (plan, out))
    (hq : EntailsWithRules realDatatypeMap realBuiltinSem names o rules q) :
    Entails realDatatypeMap out q := by
  obtain ⟨-, -, model⟩ := lowerBounded_model_iff h
  rintro i ⟨assign, m⟩
  obtain ⟨base, rulesHold⟩ := (model (i.withAnonymous assign)).mp m
  exact hq i ⟨assign, fun ax hm => base ax (List.mem_append_left _ hm), rulesHold⟩

private theorem models_named_subclass {i : Interpretation realDatatypeMap} {a b : IRI} :
    models i [.subClassOf (.named a) (.named b)] ↔ ∀ x, i.classes a x → i.classes b x := by
  constructor
  · rintro ⟨_, h⟩ x hx
    have hs := h (.subClassOf (.named a) (.named b)) (by simp)
    exact hs x hx
  · intro h
    exact satisfies_models fun ax hm => by
      cases List.mem_singleton.mp hm
      exact h

/-- The compiled ontology has exactly the original named class subsumptions.
    The forward model construction preserves the object domain and all class
    interpretations, including the object witnessing a false subsumption. -/
theorem lowerBounded_subsumption_iff {o : Ontology} {rules : List SWRLRule} {names : List IRI}
    {plan : BoundedInput} {out : Ontology} (h : lowerBounded o rules names = some (plan, out))
    (a b : IRI) :
    Entails realDatatypeMap out [.subClassOf (.named a) (.named b)] ↔
      EntailsWithRules realDatatypeMap realBuiltinSem names o rules
        [.subClassOf (.named a) (.named b)] := by
  obtain ⟨hAdmission, lits, equiv⟩ := lowerBounded_model_iff h
  constructor
  · rintro ent i ⟨assign, base, rule⟩
    obtain ⟨_, c, bounded, rulesHold⟩ :=
      compactRuleModel hAdmission lits (j := i.withAnonymous assign) base rule
    have encoded := satisfies_models ((equiv c.transport.interpretation).mpr ⟨bounded, rulesHold⟩)
    have sub := models_named_subclass.mp (ent c.transport.interpretation encoded)
    exact models_named_subclass.mpr sub
  · rintro ent i ⟨assign, model⟩
    obtain ⟨base, rulesHold⟩ := (equiv (i.withAnonymous assign)).mp model
    exact ent i ⟨assign, (fun ax hm => base ax (List.mem_append_left _ hm)), rulesHold⟩

/-! ### Data-free entailments

The compaction behind `lowerBounded` changes only data values, so every axiom whose
truth does not read data properties has the same entailments in the compiled ontology
as in the ontology with its rules. Realization and materialization of the compiled
ontology therefore report exactly the rule-aware class and object facts. -/

/-- Class expressions that never read a data property. -/
def classDataFree : ClassExpr → Bool
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ => true
  | .complement c | .objectSome _ c | .objectAll _ c | .objectMin _ _ c
  | .objectMax _ _ c | .objectExact _ _ c => classDataFree c
  | .intersection a b | .union a b => classDataFree a && classDataFree b
  | _ => false

/-- Axioms whose truth reads no data property. -/
def transferable : Axiom → Bool
  | .subClassOf a b => classDataFree a && classDataFree b
  | .equivalentClasses cs => cs.all classDataFree
  | .classAssertion c _ => classDataFree c
  | .objectAssertion .. | .negativeObjectAssertion .. | .sameIndividuals _
  | .differentIndividuals _ | .subObjectProperty .. => true
  | _ => false

private theorem classCompatible_of_dataFree {j : Interpretation realDatatypeMap}
    (t : DataTransport.Transport j) :
    ∀ c, classDataFree c = true → t.classCompatible c := by
  intro c
  induction c with
  | named | oneOf | objectValue | objectSelf => intro _; trivial
  | complement c ih => exact ih
  | objectSome _ c ih | objectAll _ c ih | objectMin _ _ c ih | objectMax _ _ c ih
  | objectExact _ _ c ih => exact ih
  | intersection a b iha ihb | union a b iha ihb =>
    intro h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨iha ha, ihb hb⟩
  | dataSome | dataAll | dataValue | dataMin | dataMax | dataExact =>
    intro h; simp [classDataFree] at h

private theorem transfer_back {j : Interpretation realDatatypeMap}
    (t : DataTransport.Transport j) {q : Axiom} (hq : transferable q = true) :
    axiomHolds t.interpretation q → axiomHolds j q := by
  have cc := classCompatible_of_dataFree t
  cases q with
  | subClassOf a b =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hq
    intro H x hx
    exact (t.classHolds_iff (cc b hb) x).mp (H x ((t.classHolds_iff (cc a ha) x).mpr hx))
  | equivalentClasses cs =>
    have hall := List.all_eq_true.mp hq
    intro H a ha b hb x
    exact (t.classHolds_iff (cc a (hall a ha)) x).symm.trans
      ((H a ha b hb x).trans (t.classHolds_iff (cc b (hall b hb)) x))
  | classAssertion c ind =>
    intro H
    exact (t.classHolds_iff (cc c hq) (j.individuals ind)).mp H
  | objectAssertion | negativeObjectAssertion | sameIndividuals | differentIndividuals
  | subObjectProperty => exact id
  | _ => simp [transferable] at hq

/-- The compiled ontology has exactly the rule-aware entailments among data-free axioms
    whose truth ignores anonymous individuals. -/
theorem lowerBounded_entails_iff {o : Ontology} {rules : List SWRLRule} {names : List IRI}
    {plan : BoundedInput} {out : Ontology} (h : lowerBounded o rules names = some (plan, out))
    {q : Axiom} (hq : transferable q = true)
    (hanon : ∀ (i : Interpretation realDatatypeMap) assign,
      axiomHolds (i.withAnonymous assign) q ↔ axiomHolds i q) :
    Entails realDatatypeMap out [q] ↔
      EntailsWithRules realDatatypeMap realBuiltinSem names o rules [q] := by
  obtain ⟨hAdmission, lits, equiv⟩ := lowerBounded_model_iff h
  have single (i : Interpretation realDatatypeMap) : models i [q] ↔ axiomHolds i q := by
    constructor
    · rintro ⟨assign, hsat⟩
      exact (hanon i assign).mp (hsat q (List.mem_cons_self ..))
    · intro hax
      obtain ⟨x₀⟩ := i.objectNonempty
      refine ⟨fun _ _ => x₀, fun a ha => ?_⟩
      simp only [List.mem_singleton] at ha
      subst ha
      exact (hanon i _).mpr hax
  constructor
  · rintro ent i ⟨assign, base, rule⟩
    obtain ⟨_, c, bounded, rulesHold⟩ :=
      compactRuleModel hAdmission lits (j := i.withAnonymous assign) base rule
    have encoded := satisfies_models ((equiv c.transport.interpretation).mpr ⟨bounded, rulesHold⟩)
    have hq' := (single _).mp (ent c.transport.interpretation encoded)
    exact (single i).mpr ((hanon i assign).mp (transfer_back c.transport hq hq'))
  · rintro ent i ⟨assign, model⟩
    obtain ⟨base, rulesHold⟩ := (equiv (i.withAnonymous assign)).mp model
    exact ent i ⟨assign, (fun ax hm => base ax (List.mem_append_left _ hm)), rulesHold⟩

/-- Every data-free query axiom (`negateQueryAxiom` accepts it, so its truth ignores
    anonymous individuals) has the same entailment status in the compiled ontology. -/
theorem lowerBounded_query_entails_iff {o : Ontology} {rules : List SWRLRule} {names : List IRI}
    {plan : BoundedInput} {out : Ontology} (h : lowerBounded o rules names = some (plan, out))
    {q negQ : Axiom} (hq : transferable q = true)
    (hneg : SROIQD.Termination.ExactQuery.negateQueryAxiom q = some negQ) :
    Entails realDatatypeMap out [q] ↔
      EntailsWithRules realDatatypeMap realBuiltinSem names o rules [q] :=
  lowerBounded_entails_iff h hq fun i _ =>
    (SROIQD.Termination.ExactQuery.negateQueryAxiom_spec i hneg).2.1 _

/-- Object-property inclusions read no individual, so anonymous individuals are irrelevant. -/
theorem lowerBounded_subObjectProperty_iff {o : Ontology} {rules : List SWRLRule}
    {names : List IRI} {plan : BoundedInput} {out : Ontology}
    (h : lowerBounded o rules names = some (plan, out)) (r s : ObjectProperty) :
    Entails realDatatypeMap out [.subObjectProperty r s] ↔
      EntailsWithRules realDatatypeMap realBuiltinSem names o rules [.subObjectProperty r s] :=
  lowerBounded_entails_iff h rfl fun _ _ => Iff.rfl

#print axioms lowerBounded_entails_iff
#print axioms lowerBounded_query_entails_iff
#print axioms lowerBounded_subObjectProperty_iff
#print axioms checkSlot_sound
#print axioms extractSlots
#print axioms checkOntology_sound
#print axioms successorAtoms_sound
#print axioms admitInput_model_bound
#print axioms admitInput_bounded_owl_sat_iff
#print axioms checkRule_transport
#print axioms admitInput_bounded_swrl_sat_iff
#print axioms lowerBounded_sat_iff
#print axioms lowerBounded_subsumption_iff
end Sabrina.OWL2.SWRL.ValueBounds
