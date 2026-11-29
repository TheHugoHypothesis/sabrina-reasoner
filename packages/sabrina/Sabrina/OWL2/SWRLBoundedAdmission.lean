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

/-- The nominal range restriction preserves satisfiability of the original
    OWL ontology together with all admitted SWRL rules. No arithmetic
    built-in is erased by this theorem. -/
theorem admitInput_bounded_swrl_sat_iff {o : Ontology} {rules : List SWRLRule}
    {names : List IRI} {plan : BoundedInput}
    (h : admitInput o rules names = .ok plan) (hl : plan.checkLiterals = true) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem names (o ++ plan.owlExtension names) rules ↔
      SatisfiableWithRules realDatatypeMap realBuiltinSem names o rules := by
  constructor
  · rintro ⟨i, assign, model, rulesHold⟩
    exact ⟨i, assign, (fun ax hm => model ax (List.mem_append_left _ hm)), rulesHold⟩
  · rintro ⟨i, assign, model, rulesHold⟩
    let j := i.withAnonymous assign
    obtain ⟨checked, allRules, limit⟩ := admitInput_checks h
    obtain ⟨goodSlots, goodAxioms⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨slots, slotsBound, source⟩ := extractSlots (i := j) model names plan.properties goodSlots
    obtain ⟨c⟩ := exists_named_compaction j names plan.anchor slots
    have ordinary (p : IRI) (hp : p ∈ plan.properties) : p ≠ topDataProperty :=
      (checkSlot_sound (i := j) model (List.all_eq_true.mp goodSlots p hp)).1
    have hTop : topDataProperty ∉ plan.properties := fun hm => ordinary _ hm rfl
    have cover (n : Nat) (hn : n ≤ plan.anchor + 2 * slots.length) :
        ∃ l ∈ plan.literals, j.literalValue l = naturalValue j n :=
      plan.literalCoverage hl j n (by omega)
    have compat (ax : Axiom) (ha : ax ∈ o) : c.transport.axiomCompatible ax :=
      checkAxiom_sound c source (List.all_eq_true.mp goodAxioms ax ha)
    refine ⟨c.transport.interpretation, directModelWithRules _ ?_ ?_⟩
    · exact c.satisfies_bounded_extension model compat plan.properties hTop plan.literals cover source
    · intro r hr
      exact checkRule_transport c ordinary source (List.all_eq_true.mp allRules r hr) (rulesHold r hr)

#print axioms checkSlot_sound
#print axioms extractSlots
#print axioms checkOntology_sound
#print axioms successorAtoms_sound
#print axioms admitInput_model_bound
#print axioms admitInput_bounded_owl_sat_iff
#print axioms checkRule_transport
#print axioms admitInput_bounded_swrl_sat_iff

end Sabrina.OWL2.SWRL.ValueBounds
