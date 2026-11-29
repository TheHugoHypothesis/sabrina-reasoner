import Sabrina.OWL2.SWRLBoundedModel
import Sabrina.ALCH.Hierarchy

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
    ∃ slots : List Nat, slots.length ≤ names.length * props.length ∧
      ∃ c : NamedCompaction i names anchor slots,
        satisfies c.transport.interpretation o ∧
        (∀ p ∈ props, ∀ a ∈ names, ∀ v,
          c.transport.interpretation.dataProperties p (i.individuals (.named a)) v →
            ∃ n ≤ anchor + 2 * (names.length * props.length), v = naturalValue i n) := by
  obtain ⟨hs, hax⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨slots, hn, source⟩ := extractSlots ho names props hs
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
  else .ok ⟨props, anchor, anchor + 2 * (names.length * props.length)⟩

theorem admitInput_checks {o : Ontology} {rules : List SWRLRule} {names : List IRI}
    {plan : BoundedInput} (h : admitInput o rules names = .ok plan) :
    checkOntology o plan.anchor plan.properties = true ∧
    rules.all (checkRule names plan.properties plan.anchor) = true ∧
    plan.limit = plan.anchor + 2 * (names.length * plan.properties.length) := by
  cases hs : (boundedProperties o rules).all (checkSlot o) <;>
    cases ha : o.all (checkAxiom (chooseAnchor o rules) (boundedProperties o rules)) <;>
    cases hr : rules.all (checkRule names (boundedProperties o rules) (chooseAnchor o rules)) <;>
    simp [admitInput, hs, ha, hr] at h
  subst plan
  exact ⟨Bool.and_eq_true_iff.mpr ⟨hs, ha⟩, hr, rfl⟩

theorem admitInput_model_bound {i : Interpretation realDatatypeMap}
    {o : Ontology} {rules : List SWRLRule} {names : List IRI} {plan : BoundedInput}
    (h : admitInput o rules names = .ok plan) (ho : satisfies i o) :
    ∃ slots : List Nat, slots.length ≤ names.length * plan.properties.length ∧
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

#print axioms checkSlot_sound
#print axioms extractSlots
#print axioms checkOntology_sound
#print axioms successorAtoms_sound
#print axioms admitInput_model_bound
#print axioms admitInput_bounded_owl_sat_iff

end Sabrina.OWL2.SWRL.ValueBounds
