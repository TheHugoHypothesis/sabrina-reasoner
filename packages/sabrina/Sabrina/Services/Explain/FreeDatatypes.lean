import Sabrina.Services.Rules.SWRLReduction.RuledForm

/-!
# Datatypes without a definition

A part of an ontology can use a datatype and leave out its `DatatypeDefinition`. The datatype then
stands for any set of data values. `freeSolve` extends an exact consistency check to such inputs by
adding definitions, which the check already handles:

* A model of the ontology with **some** definition added is a model of the ontology, so one
  consistent candidate settles "consistent" (`sat_of_addDef`).
* A datatype contains some of the finitely many literals `L` and not the others, and what it
  contains besides can be named by a fresh datatype. If every such case is inconsistent, so is the
  ontology (`exists_case`). In a case, what is left of the datatype can be forgotten
  (`weakForm`).

An input that no candidate satisfies and some case leaves open stays undecided.
-/

set_option autoImplicit false

namespace Sabrina.OWL2.Justification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.SWRL
open Sabrina.OWL2.RealTransferFull (axDatatypes ceDatatypes drDatatypes axiomsLiterals axiomsEndpoints)

/-! ## 1. The cases -/

/-- The parts of a list. -/
def parts {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => parts l ++ (parts l).map (a :: ·)

theorem filter_mem_parts {α : Type} (p : α → Bool) : ∀ l : List α, l.filter p ∈ parts l
  | [] => List.mem_singleton_self _
  | a :: l => by
    have ih := filter_mem_parts p l
    cases h : p a with
    | true =>
      rw [List.filter_cons_of_pos h]
      exact List.mem_append_right _ (List.mem_map_of_mem ih)
    | false =>
      rw [List.filter_cons_of_neg (by simp [h])]
      exact List.mem_append_left _ ih

/-- The literals `S` of `L`, and outside `L` the values of `rest`. -/
def caseRange (L S : List Literal) (rest : DataRange) : DataRange :=
  let rest := if L.isEmpty then rest else .intersection rest (.complement (.oneOf L))
  if S.isEmpty then rest else .union (.oneOf S) rest

theorem caseRange_holds {dm : DatatypeMap} (i : Interpretation dm) (L S : List Literal)
    (rest : DataRange) (y : i.Data) :
    dataHolds i y (caseRange L S rest) ↔
      (∃ l ∈ S, y = i.literalValue l) ∨ dataHolds i y rest ∧ ¬ ∃ l ∈ L, y = i.literalValue l := by
  unfold caseRange
  cases L <;> cases S <;> simp [dataHolds, eq_comm]

def addDef (o : Ontology) (t : IRI) (d : DataRange) : Ontology := o ++ [.datatypeDefinition t d]

/-- Whether neither the axioms nor the rules mention `t'`: replacing it by `t` changes nothing. -/
def freshFor (t' t : IRI) (o : Ontology) (rules : List SWRLRule) : Bool :=
  let defs : DatatypeDefs := [(t', .datatype t)]
  t' != t && t' != literalDatatype && !supportedDatatype t' &&
    o.all (fun
      | .datatypeDefinition d b => d != t' && unfoldDataRange defs b == some b
      | ax => unfoldAxiom defs ax == some (some ax)) &&
    rules.all fun r => unfoldRule defs r == some r

section Spec

variable {N : List IRI} {rules : List SWRLRule}

abbrev SatR (N : List IRI) (rules : List SWRLRule) (o : Ontology) : Prop :=
  SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules

theorem sat_of_addDef {o : Ontology} {t : IRI} {d : DataRange} (h : SatR N rules (addDef o t d)) :
    SatR N rules o := by
  obtain ⟨i, assign, hs, hr⟩ := h
  exact ⟨i, assign, fun ax hax => hs ax (List.mem_append_left _ hax), hr⟩

/-- **A model puts some of the literals `L` in the datatype `t`**, and a fresh datatype can name what
    `t` contains besides. -/
theorem exists_case {o : Ontology} {t t' : IRI} (L : List Literal)
    (hf : freshFor t' t o rules = true) (h : SatR N rules o) :
    ∃ S ∈ parts L, SatR N rules (addDef o t (caseRange L S (.datatype t'))) := by
  classical
  simp only [freshFor, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.all_eq_true]
    at hf
  obtain ⟨⟨⟨⟨hne, hnl⟩, hns⟩, hax⟩, hrl⟩ := hf
  obtain ⟨i0, assign, hs, hr⟩ := h
  let i := i0.withAnonymous assign
  have hs : satisfies i o := hs
  let defs : DatatypeDefs := [(t', .datatype t)]
  have hlook : ∀ d, d ≠ t' → defs.lookup d = none := by
    intro d hd; simp [defs, List.lookup, beq_false_of_ne hd]
  have hlit := hlook literalDatatype (fun h => hnl h.symm)
  have hbi : ∀ d, realDatatypeMap.builtin d → defs.lookup d = none := by
    intro d hd
    refine hlook d fun he => ?_
    subst he
    rw [show supportedDatatype d = true from hd] at hns
    cases hns
  let j := withExpandedDefs i defs hlit hbi
  have hjt : ∀ y, j.datatypes t y ↔ i.datatypes t y := by
    intro y
    show (match defs.lookup t with | some b => _ | none => _) ↔ _
    rw [hlook t (Ne.symm hne)]
  have hjt' : ∀ y, j.datatypes t' y ↔ i.datatypes t y := by
    intro y
    show (match defs.lookup t' with | some b => _ | none => _) ↔ _
    rw [show defs.lookup t' = some (.datatype t) by simp [defs, List.lookup]]
    show dataHolds i y (expandRange defs defs.length (.datatype t)) ↔ _
    rw [expandRange_none defs _ (hlook t (Ne.symm hne))]
    exact Iff.rfl
  let S := L.filter fun l => decide (i.datatypes t (i.literalValue l))
  refine ⟨S, filter_mem_parts _ L, j, modelsWithRules_of_holds (fun ax ha => ?_) fun r hrm => ?_⟩
  · rcases List.mem_append.mp ha with ha | ha
    · have hk := hax ax ha
      have hi := hs ax ha
      split at hk
      · rename_i d b _
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hk
        obtain ⟨hd, hb⟩ := hk
        unfold unfoldDataRange at hb
        split at hb
        · cases hb
        rename_i hno
        have hb := Option.some.inj hb
        intro y
        have h1 : j.datatypes d y ↔ i.datatypes d y := by
          show (match defs.lookup d with | some b => _ | none => _) ↔ _
          rw [hlook d hd]
        have h2 := withExpandedDefs_dataHolds i hlit hbi b y (Bool.not_eq_true _ ▸ hno)
        rw [hb] at h2
        exact h1.trans ((hi y).trans h2.symm)
      · exact (unfoldAxiom_bwd_iff i hlit hbi (beq_iff_eq.mp hk)).mpr hi
    · rw [List.mem_singleton.mp ha]
      intro y
      rw [caseRange_holds, hjt]
      show _ ↔ _ ∨ j.datatypes t' y ∧ _
      rw [hjt']
      constructor
      · intro hy
        by_cases hl : ∃ l ∈ L, y = i.literalValue l
        · obtain ⟨l, hl, rfl⟩ := hl
          exact .inl ⟨l, List.mem_filter.mpr ⟨hl, by simpa using hy⟩, rfl⟩
        · exact .inr ⟨hy, hl⟩
      · rintro (⟨l, hl, he⟩ | ⟨hy, -⟩)
        · have := (List.mem_filter.mp hl).2
          rw [show y = i.literalValue l from he]
          simpa using this
        · exact hy
  · exact unfoldRule_bwd realBuiltinSem i hlit hbi
      (fun b xs => realBuiltinSem_datatypes_irrel i _ _ _ b xs) (beq_iff_eq.mp (hrl r hrm)) (hr r hrm)

end Spec

/-! ## 2. The search -/

def atomDatatypes : SWRLAtom → List IRI
  | .classAtom c _ => ceDatatypes c
  | .dataRangeAtom d _ => drDatatypes d
  | _ => []

/-- The datatypes that `o` and `rules` use and neither OWL nor `o` defines. -/
def undefinedDatatypes (o : Ontology) (rules : List SWRLRule) : List IRI :=
  let defined := o.filterMap fun | .datatypeDefinition d _ => some d | _ => none
  (o.flatMap axDatatypes ++ rules.flatMap fun r => (r.body ++ r.head).flatMap atomDatatypes)
    |>.eraseDups.filter fun t =>
      t != literalDatatype && !supportedDatatype t && !defined.contains t

/-- Every value, no value. -/
def allValues : DataRange := .datatype literalDatatype
/-- An empty enumeration: on `¬rdfs:Literal`, which says the same, the engines branch at every
    individual. -/
def noValues : DataRange := .oneOf []

/-! ### Forgetting undefined datatypes

`weakForm` puts every value for a positive use of an undefined datatype and no value for a negative
one. The result has no undefined datatype and follows from the ontology, so if it is inconsistent the
ontology is too. After a split on the literals nothing else about the datatype is lost that matters
for them. -/

def weakRange (us : List IRI) (pos : Bool) : DataRange → DataRange
  | .datatype t => if us.contains t then (if pos then allValues else noValues) else .datatype t
  | .restriction t fs =>
    if us.contains t then (if pos then allValues else noValues) else .restriction t fs
  | .complement d => .complement (weakRange us (!pos) d)
  | .intersection a b => .intersection (weakRange us pos a) (weakRange us pos b)
  | .union a b => .union (weakRange us pos a) (weakRange us pos b)
  | .oneOf ls => .oneOf ls

def weakClass (us : List IRI) (pos : Bool) : ClassExpr → ClassExpr
  | .complement c => .complement (weakClass us (!pos) c)
  | .intersection a b => .intersection (weakClass us pos a) (weakClass us pos b)
  | .union a b => .union (weakClass us pos a) (weakClass us pos b)
  | .objectSome r c => .objectSome r (weakClass us pos c)
  | .objectAll r c => .objectAll r (weakClass us pos c)
  | .objectMin n r c => .objectMin n r (weakClass us pos c)
  | .objectMax n r c => .objectMax n r (weakClass us (!pos) c)
  | .objectExact n r c =>
    .intersection (.objectMin n r (weakClass us pos c)) (.objectMax n r (weakClass us (!pos) c))
  | .dataSome p d => .dataSome p (weakRange us pos d)
  | .dataAll p d => .dataAll p (weakRange us pos d)
  | .dataMin n p d => .dataMin n p (weakRange us pos d)
  | .dataMax n p d => .dataMax n p (weakRange us (!pos) d)
  | .dataExact n p d =>
    .intersection (.dataMin n p (weakRange us pos d)) (.dataMax n p (weakRange us (!pos) d))
  | c => c

/-- Axioms that follow from `ax` and use none of the datatypes `us`. -/
def weakAxiom (us : List IRI) (ax : Axiom) : List Axiom :=
  if !(axDatatypes ax).any us.contains then [ax] else
  match ax with
  | .subClassOf a b => [.subClassOf (weakClass us false a) (weakClass us true b)]
  | .equivalentClasses cs => cs.flatMap fun a =>
      cs.map fun b => .subClassOf (weakClass us false a) (weakClass us true b)
  | .disjointClasses cs => [.disjointClasses (cs.map (weakClass us false))]
  | .disjointUnion h cs => .disjointClasses (cs.map (weakClass us false)) ::
      cs.map fun c => .subClassOf (weakClass us false c) (.named h)
  | .objectPropertyDomain r c => [.objectPropertyDomain r (weakClass us true c)]
  | .objectPropertyRange r c => [.objectPropertyRange r (weakClass us true c)]
  | .dataPropertyDomain p c => [.dataPropertyDomain p (weakClass us true c)]
  | .dataPropertyRange p d => [.dataPropertyRange p (weakRange us true d)]
  | .hasKey c rs ds => [.hasKey (weakClass us false c) rs ds]
  | .classAssertion c a => [.classAssertion (weakClass us true c) a]
  | _ => []

section Weak

variable {dm : DatatypeMap} (i : Interpretation dm) (us : List IRI)

theorem weakRange_spec : ∀ (d : DataRange) (y : i.Data),
    (dataHolds i y d → dataHolds i y (weakRange us true d)) ∧
      (dataHolds i y (weakRange us false d) → dataHolds i y d) := by
  have hall : ∀ y, dataHolds i y allValues := i.literalDatatypeExt
  intro d
  induction d with
  | datatype t =>
    intro y
    simp only [weakRange]
    split
    · exact ⟨fun _ => hall y, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
    · exact ⟨id, id⟩
  | restriction t fs =>
    intro y
    simp only [weakRange]
    split
    · exact ⟨fun _ => hall y, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
    · exact ⟨id, id⟩
  | complement d ih => exact fun y => ⟨fun h hw => h ((ih y).2 hw), fun h hd => h ((ih y).1 hd)⟩
  | intersection a b iha ihb =>
    exact fun y => ⟨fun h => ⟨(iha y).1 h.1, (ihb y).1 h.2⟩, fun h => ⟨(iha y).2 h.1, (ihb y).2 h.2⟩⟩
  | union a b iha ihb =>
    exact fun y => ⟨Or.imp (iha y).1 (ihb y).1, Or.imp (iha y).2 (ihb y).2⟩
  | oneOf ls => exact fun _ => ⟨id, id⟩

theorem atLeast_mono {α : Type} {n : Nat} {p q : α → Prop} (h : ∀ x, p x → q x) :
    AtLeast n p → AtLeast n q :=
  fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun x hx => h x (hp x hx)⟩

theorem weakClass_spec : ∀ (c : ClassExpr) (x : i.Object),
    (classHolds i x c → classHolds i x (weakClass us true c)) ∧
      (classHolds i x (weakClass us false c) → classHolds i x c) := by
  intro c
  induction c with
  | complement c ih => exact fun x => ⟨fun h hw => h ((ih x).2 hw), fun h hc => h ((ih x).1 hc)⟩
  | intersection a b iha ihb =>
    exact fun x => ⟨fun h => ⟨(iha x).1 h.1, (ihb x).1 h.2⟩, fun h => ⟨(iha x).2 h.1, (ihb x).2 h.2⟩⟩
  | union a b iha ihb =>
    exact fun x => ⟨Or.imp (iha x).1 (ihb x).1, Or.imp (iha x).2 (ihb x).2⟩
  | objectSome r c ih =>
    exact fun x => ⟨fun ⟨y, h, hc⟩ => ⟨y, h, (ih y).1 hc⟩, fun ⟨y, h, hc⟩ => ⟨y, h, (ih y).2 hc⟩⟩
  | objectAll r c ih =>
    exact fun x => ⟨fun h y hr => (ih y).1 (h y hr), fun h y hr => (ih y).2 (h y hr)⟩
  | objectMin n r c ih =>
    exact fun x => ⟨atLeast_mono fun y h => ⟨h.1, (ih y).1 h.2⟩,
      atLeast_mono fun y h => ⟨h.1, (ih y).2 h.2⟩⟩
  | objectMax n r c ih =>
    exact fun x => ⟨mt (atLeast_mono fun y h => ⟨h.1, (ih y).2 h.2⟩),
      mt (atLeast_mono fun y h => ⟨h.1, (ih y).1 h.2⟩)⟩
  | objectExact n r c ih =>
    exact fun x =>
      ⟨fun h => ⟨atLeast_mono (fun y h => ⟨h.1, (ih y).1 h.2⟩) h.1,
        mt (atLeast_mono fun y h => ⟨h.1, (ih y).2 h.2⟩) h.2⟩,
       fun h => ⟨atLeast_mono (fun y h => ⟨h.1, (ih y).2 h.2⟩) h.1,
        mt (atLeast_mono fun y h => ⟨h.1, (ih y).1 h.2⟩) h.2⟩⟩
  | dataSome p d =>
    exact fun x => ⟨fun ⟨y, h, hd⟩ => ⟨y, h, (weakRange_spec i us d y).1 hd⟩,
      fun ⟨y, h, hd⟩ => ⟨y, h, (weakRange_spec i us d y).2 hd⟩⟩
  | dataAll p d =>
    exact fun x => ⟨fun h y hr => (weakRange_spec i us d y).1 (h y hr),
      fun h y hr => (weakRange_spec i us d y).2 (h y hr)⟩
  | dataMin n p d =>
    exact fun x => ⟨atLeast_mono fun y h => ⟨h.1, (weakRange_spec i us d y).1 h.2⟩,
      atLeast_mono fun y h => ⟨h.1, (weakRange_spec i us d y).2 h.2⟩⟩
  | dataMax n p d =>
    exact fun x => ⟨mt (atLeast_mono fun y h => ⟨h.1, (weakRange_spec i us d y).2 h.2⟩),
      mt (atLeast_mono fun y h => ⟨h.1, (weakRange_spec i us d y).1 h.2⟩)⟩
  | dataExact n p d =>
    exact fun x =>
      ⟨fun h => ⟨atLeast_mono (fun y h => ⟨h.1, (weakRange_spec i us d y).1 h.2⟩) h.1,
        mt (atLeast_mono fun y h => ⟨h.1, (weakRange_spec i us d y).2 h.2⟩) h.2⟩,
       fun h => ⟨atLeast_mono (fun y h => ⟨h.1, (weakRange_spec i us d y).2 h.2⟩) h.1,
        mt (atLeast_mono fun y h => ⟨h.1, (weakRange_spec i us d y).1 h.2⟩) h.2⟩⟩
  | _ => exact fun _ => ⟨id, id⟩

theorem weakAxiom_holds {ax : Axiom} (h : axiomHolds i ax) :
    ∀ a ∈ weakAxiom us ax, axiomHolds i a := by
  have up := fun c x => (weakClass_spec i us c x).1
  have low := fun c x => (weakClass_spec i us c x).2
  have disj : ∀ {cs : List ClassExpr},
      cs.Pairwise (fun a b => ∀ x, ¬ (classHolds i x a ∧ classHolds i x b)) →
      axiomHolds i (.disjointClasses (cs.map (weakClass us false))) := fun h =>
    List.pairwise_map.mpr (h.imp fun {a b} hab x hx => hab x ⟨low a x hx.1, low b x hx.2⟩)
  intro a ha
  unfold weakAxiom at ha
  split at ha
  · rw [List.mem_singleton.mp ha]; exact h
  cases ax with
  | subClassOf c d =>
    rw [List.mem_singleton.mp ha]
    exact fun x hx => up d x (h x (low c x hx))
  | equivalentClasses cs =>
    obtain ⟨c, hc, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    exact fun x hx => up d x ((h c hc d hd x).mp (low c x hx))
  | disjointClasses cs => rw [List.mem_singleton.mp ha]; exact disj h
  | disjointUnion u cs =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact disj h.2
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      exact fun x hx => (h.1 x).mpr ⟨c, hc, low c x hx⟩
  | objectPropertyDomain r c =>
    rw [List.mem_singleton.mp ha]; exact fun x y hr => up c x (h x y hr)
  | objectPropertyRange r c =>
    rw [List.mem_singleton.mp ha]; exact fun x y hr => up c y (h x y hr)
  | dataPropertyDomain p c =>
    rw [List.mem_singleton.mp ha]; exact fun x y hr => up c x (h x y hr)
  | dataPropertyRange p d =>
    rw [List.mem_singleton.mp ha]
    exact fun x y hr => (weakRange_spec i us d y).1 (h x y hr)
  | hasKey c rs ds =>
    rw [List.mem_singleton.mp ha]
    exact fun x y hx hy => h x y (low c x hx) (low c y hy)
  | classAssertion c a => rw [List.mem_singleton.mp ha]; exact up c _ h
  | _ => cases ha

end Weak

/-- A range that halves the intervals between the numbers `qs`, the numbers beyond them, and the
    strings longer than `n`. -/
def halving (qs : List Rat) (n : Nat) : DataRange :=
  let qs := qs.eraseDups.mergeSort (fun a b => decide (a ≤ b))
  let facet (name : String) (q : Rat) : List Facet :=
    ((valueToLiteral? (.number q)).map fun l => ⟨xsd name, l⟩).toList
  let gaps := (qs.zip (qs.drop 1)).map fun (a, b) =>
    DataRange.restriction owlRational (facet "minInclusive" ((a + b) / 2) ++ facet "maxExclusive" b)
  let top := .restriction owlRational (facet "minInclusive" (qs.getLastD 0 + 1000))
  let bottom := .restriction owlRational (facet "maxInclusive" (qs.headD 0 - 1000))
  let long := .restriction (xsd "string") [⟨xsd "minLength", ⟨toString (n + 8), xsd "integer"⟩⟩]
  gaps.foldl .union (.union (.union top bottom) long)

/-- Definitions to try for a datatype. -/
def candidateRanges (L : List Literal) (half : DataRange) : List DataRange :=
  [noValues, allValues, half] ++ (parts L).flatMap fun S =>
    [caseRange L S noValues, caseRange L S allValues, caseRange L S half]

def freshName (t : IRI) : IRI := s!"urn:sabrina:rest-of:{t}"

/-- A data property range as the class axiom that says the same. The tableau expands the class axiom,
    and so meets a datatype and its complement at one value. Only for ranges with a datatype of
    `us`. -/
def rangeAsClass (us : List IRI) : Axiom → Axiom
  | .dataPropertyRange p d =>
    if (drDatatypes d).any us.contains then .subClassOf (.named thing) (.dataAll p d)
    else .dataPropertyRange p d
  | ax => ax

theorem rangeAsClass_iff {dm : DatatypeMap} (i : Interpretation dm) (us : List IRI) (ax : Axiom) :
    axiomHolds i (rangeAsClass us ax) ↔ axiomHolds i ax := by
  cases ax with
  | dataPropertyRange p d =>
    simp only [rangeAsClass]
    split
    case isFalse => exact Iff.rfl
    exact ⟨fun h x y hxy => h x (i.thingExt x) y hxy, fun h x _ y hxy => h x y hxy⟩
  | _ => exact Iff.rfl

/-- A functional property with a value in a datatype has all its values there: `∃p.t ⊑ ∀p.t` for the
    functional properties of `o` and the datatypes it leaves undefined. -/
def functionalAxioms (o : Ontology) : Ontology :=
  let ts := undefinedDatatypes o []
  o.flatMap fun
    | .functionalDataProperty p =>
      ts.map fun t => .subClassOf (.dataSome p (.datatype t)) (.dataAll p (.datatype t))
    | _ => []

theorem functionalAxioms_hold {dm : DatatypeMap} {i : Interpretation dm} {o : Ontology}
    (h : satisfies i o) : satisfies i (functionalAxioms o) := by
  intro ax hax
  obtain ⟨a, ha, hax⟩ := List.mem_flatMap.mp hax
  have hs := h a ha
  split at hax
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hax
    rintro x ⟨y, hxy, hy⟩ z hxz
    rw [hs x z y hxz hxy]
    exact hy
  · cases hax

/-- `o` in the form in which the tableau, and not the data solver, meets its undefined datatypes. -/
def tableauForm (o : Ontology) : Ontology :=
  let defined := o.filterMap fun
    | .datatypeDefinition t _ => some t
    | _ => none
  o.map (rangeAsClass (undefinedDatatypes o [] ++ defined)) ++ functionalAxioms o

theorem sat_tableauForm {N : List IRI} {rules : List SWRLRule} {o : Ontology} :
    SatR N rules (tableauForm o) ↔ SatR N rules o := by
  refine exists_congr fun i => exists_congr fun assign => and_congr ⟨fun h ax hax => ?_, fun h ax hax => ?_⟩ Iff.rfl
  · exact (rangeAsClass_iff _ _ ax).mp (h _ (List.mem_append_left _ (List.mem_map_of_mem hax)))
  · rcases List.mem_append.mp hax with hax | hax
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hax
      exact (rangeAsClass_iff _ _ a).mpr (h a ha)
    · exact functionalAxioms_hold h ax hax

/-- `o` with its definitions unfolded and its undefined datatypes forgotten; `none` when the rules
    use a defined or undefined datatype. -/
def weakForm (rules : List SWRLRule) (o : Ontology) : Option Ontology :=
  (unfoldRuled o rules).bind fun (o', rules') =>
    if rules' == rules then some (o'.flatMap (weakAxiom (undefinedDatatypes o' []))) else none

theorem sat_weakForm {N : List IRI} {rules : List SWRLRule} {o w : Ontology}
    (h : weakForm rules o = some w) (hs : SatR N rules o) : SatR N rules w := by
  obtain ⟨⟨o', rules'⟩, hu, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i hr
    cases h
    rw [beq_iff_eq.mp hr] at hu
    obtain ⟨i, assign, ho, hrl⟩ := (unfoldRuled_sat_iff hu).mp hs
    refine ⟨i, assign, fun ax hax => ?_, hrl⟩
    obtain ⟨a, ha, hax⟩ := List.mem_flatMap.mp hax
    exact weakAxiom_holds _ _ (ho a ha) ax hax
  · cases h

/-- Is the `weakForm` inconsistent? -/
def weakRefutes (solve : Ontology → Option Bool) (rules : List SWRLRule) (o : Ontology) : Bool :=
  match weakForm rules o with
  | some w => solve w == some false
  | none => false

theorem weakRefutes_sound {solve : Ontology → Option Bool} {rules : List SWRLRule} {N : List IRI}
    (hsolve : ∀ o b, solve o = some b → (b = true ↔ SatR N rules o)) {o : Ontology}
    (h : weakRefutes solve rules o = true) : false = true ↔ SatR N rules o := by
  unfold weakRefutes at h
  split at h
  · rename_i w hw
    exact ⟨fun h => (by cases h), fun hs =>
      (hsolve _ _ (beq_iff_eq.mp h)).mpr (sat_weakForm hw hs)⟩
  · cases h

/-- `solve`, and where it is undecided `solve` on the `weakForm`. -/
def solveWeak (solve : Ontology → Option Bool) (rules : List SWRLRule) (o : Ontology) :
    Option Bool :=
  match solve o with
  | some b => some b
  | none => if weakRefutes solve rules o then some false else none

theorem solveWeak_exact {solve : Ontology → Option Bool} {rules : List SWRLRule} {N : List IRI}
    (hsolve : ∀ o b, solve o = some b → (b = true ↔ SatR N rules o)) (o : Ontology) (b : Bool)
    (h : solveWeak solve rules o = some b) : b = true ↔ SatR N rules o := by
  unfold solveWeak at h
  split at h
  · rename_i hb; cases h; exact hsolve _ _ hb
  · split at h
    · rename_i hw; cases h; exact weakRefutes_sound hsolve hw
    · cases h

/-- `solveWeak`, and where it is undecided `solve` on the `tableauForm`, which is slow on a large
    ontology. -/
def solveForms (solve : Ontology → Option Bool) (rules : List SWRLRule) (o : Ontology) :
    Option Bool :=
  match solveWeak solve rules o with
  | some b => some b
  | none => solve (tableauForm o)

theorem solveForms_exact {solve : Ontology → Option Bool} {rules : List SWRLRule} {N : List IRI}
    (hsolve : ∀ o b, solve o = some b → (b = true ↔ SatR N rules o)) (o : Ontology) (b : Bool)
    (h : solveForms solve rules o = some b) : b = true ↔ SatR N rules o := by
  unfold solveForms at h
  split at h
  · rename_i hb; cases h; exact solveWeak_exact hsolve _ _ hb
  · exact (hsolve _ _ h).trans sat_tableauForm

/-- Decide `o` where the datatypes `ts` have no definition. -/
def solveFree (solve : Ontology → Option Bool) (rules : List SWRLRule) (L : List Literal)
    (half : DataRange) : List IRI → Ontology → Option Bool
  | [], o => solve o
  | t :: ts, o =>
    if (candidateRanges L half).any fun d =>
        solveFree solve rules L half ts (addDef o t d) == some true then some true
    else if freshFor (freshName t) t o rules && (parts L).all fun S =>
        solveFree solve rules L half ts
          (addDef o t (caseRange L S (.datatype (freshName t)))) == some false then some false
    else none

theorem solveFree_exact {solve : Ontology → Option Bool} {rules : List SWRLRule} {N : List IRI}
    (hsolve : ∀ o b, solve o = some b → (b = true ↔ SatR N rules o)) {L : List Literal}
    {half : DataRange} : ∀ (ts : List IRI) {o : Ontology} {b : Bool},
      solveFree solve rules L half ts o = some b → (b = true ↔ SatR N rules o)
  | [], _, _, h => hsolve _ _ h
  | t :: ts, o, b, h => by
    unfold solveFree at h
    split at h
    · rename_i hany
      cases h
      obtain ⟨d, -, hd⟩ := List.any_eq_true.mp hany
      exact ⟨fun _ => sat_of_addDef ((solveFree_exact hsolve ts (beq_iff_eq.mp hd)).mp rfl),
        fun _ => rfl⟩
    · split at h
      · rename_i hall
        cases h
        obtain ⟨hf, hall⟩ := Bool.and_eq_true_iff.mp hall
        refine ⟨fun h => (by cases h), fun hs => ?_⟩
        obtain ⟨S, hS, hc⟩ := exists_case L hf hs
        have := beq_iff_eq.mp (List.all_eq_true.mp hall S hS)
        exact (solveFree_exact hsolve ts this).mpr hc
      · cases h

/-- The same definition for every datatype of `ts`. -/
def addDefs (o : Ontology) (ts : List IRI) (d : IRI → DataRange) : Ontology :=
  ts.foldl (fun o t => addDef o t (d t)) o

theorem sat_of_addDefs {rules : List SWRLRule} {N : List IRI} {d : IRI → DataRange} :
    ∀ (ts : List IRI) {o : Ontology}, SatR N rules (addDefs o ts d) → SatR N rules o
  | [], _, h => h
  | _ :: ts, _, h => sat_of_addDef (sat_of_addDefs ts h)

/-- Definitions for all of `ts` at once: the same for each, then one datatype apart from the rest.
    Their number is linear in `ts`. -/
def simpleDefinitions (ts : List IRI) (half : DataRange) : List (IRI → DataRange) :=
  [fun _ => noValues, fun _ => allValues, fun _ => half] ++
    if ts.length ≤ 1 then [] else ts.flatMap fun t =>
      [fun u => if u == t then allValues else noValues,
       fun u => if u == t then noValues else allValues]

/-- The literals of `o`, with both Boolean values where it uses `xsd:boolean`. -/
def literalsOf (o : Ontology) : List Literal :=
  let booleans : List Literal := if (o.flatMap axDatatypes).contains (xsd "boolean") then
    [⟨"true", xsd "boolean"⟩, ⟨"false", xsd "boolean"⟩] else []
  (axiomsLiterals o ++ booleans).eraseDups

/-- The literals to split on: `L` where that gives few cases for the datatypes `ts`, else none. -/
def splitOn (L : List Literal) (ts : List IRI) : List Literal :=
  if L.length ≤ 10 && (4 * 2 ^ L.length) ^ ts.length ≤ 4096 then L else []

/-- `solve`, also for datatypes without a definition. The steps go from cheap to expensive: the
    `weakForm`, the `simpleDefinitions`, `o` as it is, every combination of definitions with cases on
    the literals of `o` where there are few, and the same with the `tableauForm`. `solve` can work
    long on `o` as it is before it gives up. -/
def freeSolve (solve : Ontology → Option Bool) (rules : List SWRLRule) (o : Ontology) :
    Option Bool :=
  let ts := undefinedDatatypes o rules
  if ts.isEmpty then solve o
  else if weakRefutes solve rules o then some false
  else
    let L := literalsOf o
    let numbers := axiomsEndpoints o ++ L.filterMap fun l => match decodeLiteral l with
      | some (.number q) => some q
      | _ => none
    let half := halving (numbers.eraseDups.take 16)
      (L.foldl (fun n l => max n l.lexical.length) 0)
    if (simpleDefinitions ts half).any fun d => solve (addDefs o ts d) == some true then some true
    else match solve o with
      | some b => some b
      | none => freeCases solve rules (splitOn L ts) half ts o
where
  /-- The expensive steps of `freeSolve`. -/
  freeCases (solve : Ontology → Option Bool) (rules : List SWRLRule) (L : List Literal)
      (half : DataRange) (ts : List IRI) (o : Ontology) : Option Bool :=
    if ts.length ≤ 6 then
      match solveFree (solveWeak solve rules) rules L half ts o with
      | some b => some b
      | none => match solve (tableauForm o) with
        | some b => some b
        | none => solveFree (solveForms solve rules) rules L half ts o
    else solve (tableauForm o)

theorem freeCases_exact {solve : Ontology → Option Bool} {rules : List SWRLRule} {N : List IRI}
    (hsolve : ∀ o b, solve o = some b → (b = true ↔ SatR N rules o)) {L : List Literal}
    {half : DataRange} {ts : List IRI} {o : Ontology} {b : Bool}
    (h : freeSolve.freeCases solve rules L half ts o = some b) : b = true ↔ SatR N rules o := by
  unfold freeSolve.freeCases at h
  split at h
  · split at h
    · rename_i hb
      cases h
      exact solveFree_exact (solveWeak_exact hsolve) _ hb
    · split at h
      · rename_i hb
        cases h
        exact (hsolve _ _ hb).trans sat_tableauForm
      · exact solveFree_exact (solveForms_exact hsolve) _ h
  · exact (hsolve _ _ h).trans sat_tableauForm

/-- **`freeSolve` is exact where the check it extends is.** -/
theorem freeSolve_exact {solve : Ontology → Option Bool} {rules : List SWRLRule} {N : List IRI}
    (hsolve : ∀ o b, solve o = some b → (b = true ↔ SatR N rules o)) {o : Ontology} {b : Bool}
    (h : freeSolve solve rules o = some b) : b = true ↔ SatR N rules o := by
  unfold freeSolve at h
  dsimp only at h
  split at h
  · exact hsolve _ _ h
  split at h
  · rename_i hw
    cases h
    exact weakRefutes_sound hsolve hw
  split at h
  · rename_i hany
    cases h
    obtain ⟨d, -, hd⟩ := List.any_eq_true.mp hany
    exact ⟨fun _ => sat_of_addDefs _ ((hsolve _ _ (beq_iff_eq.mp hd)).mp rfl), fun _ => rfl⟩
  · split at h
    · rename_i hb
      cases h
      exact hsolve _ _ hb
    · exact freeCases_exact hsolve h

end Sabrina.OWL2.Justification
