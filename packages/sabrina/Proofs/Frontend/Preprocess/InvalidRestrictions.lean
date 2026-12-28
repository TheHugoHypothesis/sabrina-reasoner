import Sabrina.Frontend.Preprocess.InvalidRestrictions
import Sabrina.Semantics.OWL2.DirectSemantics
import Proofs.Semantics.Rules.SWRLBuiltins

/-! # What follows from the reading of invalid restrictions follows from the document

Every model of a document becomes a model of its reading by giving each unknown datatype the values that satisfy the
facets it stands for (`readInterp`). So an entailment of the reading holds in the document, whatever the datatype map
says about facets that OWL 2 does not allow. The converse fails on purpose: the reading knows less. -/

set_option autoImplicit false

namespace Sabrina.OWL2.InvalidRestrictions

open Sabrina.OWL2 Sabrina.OWL2.SWRL
open Sabrina.OWL2.Datatypes

/-! ## Different restrictions get different names -/

private def escape (l : List Char) : List Char :=
  l.flatMap fun c => if c == '|' || c == '\\' then ['\\', c] else [c]

private theorem escape_cons (c : Char) (l : List Char) :
    escape (c :: l) = (if c == '|' || c == '\\' then ['\\', c] else [c]) ++ escape l := rfl

private theorem escape_inj : ∀ (l m a b : List Char), escape l ++ '|' :: a = escape m ++ '|' :: b → l = m ∧ a = b
  | [], [], a, b, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], c :: m, a, b, h => by
    rw [escape_cons] at h
    split at h
    · exact absurd (List.cons.inj h).1 (by decide)
    · rename_i hc
      exact absurd (List.cons.inj h).1.symm (fun e => hc (by simp [e]))
  | c :: l, [], a, b, h => by
    rw [escape_cons] at h
    split at h
    · exact absurd (List.cons.inj h).1 (by decide)
    · rename_i hc
      exact absurd (List.cons.inj h).1 (fun e => hc (by simp [e]))
  | c :: l, e :: m, a, b, h => by
    rw [escape_cons, escape_cons] at h
    split at h <;> split at h
    · have h1 := List.cons.inj (List.cons.inj h).2
      have h2 := escape_inj l m a b h1.2
      exact ⟨by rw [h1.1, h2.1], h2.2⟩
    · rename_i _ he
      exact absurd (List.cons.inj h).1.symm (fun x => he (by simp [x]))
    · rename_i hc _
      exact absurd (List.cons.inj h).1 (fun x => hc (by simp [x]))
    · have h1 := List.cons.inj h
      have h2 := escape_inj l m a b h1.2
      exact ⟨by rw [h1.1, h2.1], h2.2⟩

private theorem part_inj {s t : String} {a b : List Char} (h : part s ++ a = part t ++ b) : s = t ∧ a = b := by
  have := escape_inj s.toList t.toList a b (by simpa [part, escape] using h)
  exact ⟨String.toList_injective this.1, this.2⟩

private def facetPart (f : Facet) : List Char := part f.name ++ part f.bound.lexical ++ part f.bound.datatype

private theorem facetPart_ne_nil (f : Facet) (a : List Char) : facetPart f ++ a ≠ [] := by
  simp [facetPart, part]

private theorem facets_inj : ∀ (fs gs : List Facet), fs.flatMap facetPart = gs.flatMap facetPart → fs = gs
  | [], [], _ => rfl
  | [], g :: gs, h => absurd (by simpa using h.symm) (facetPart_ne_nil g (gs.flatMap facetPart))
  | f :: fs, [], h => absurd (by simpa using h) (facetPart_ne_nil f (fs.flatMap facetPart))
  | ⟨n, l, t⟩ :: fs, ⟨n', l', t'⟩ :: gs, h => by
    simp only [List.flatMap_cons, facetPart, List.append_assoc] at h
    have h1 := part_inj h
    have h2 := part_inj h1.2
    have h3 := part_inj h2.2
    rw [facets_inj fs gs h3.2, h1.1, h2.1, h3.1]

theorem unknown_inj {s t : IRI} {fs gs : List Facet} (h : unknown s fs = unknown t gs) : s = t ∧ fs = gs := by
  have h1 := String.ofList_injective h
  rw [List.append_assoc, List.append_assoc] at h1
  have h2 := part_inj (List.append_cancel_left h1)
  exact ⟨h2.1, facets_inj _ _ h2.2⟩

theorem isUnknown_unknown (t : IRI) (fs : List Facet) : isUnknown (unknown t fs) = true := by
  simp [isUnknown, unknown, List.append_assoc]

/-! ## The model of the reading -/

variable {D : DatatypeMap}

/-- Every datatype as `i` has it, and an unknown one with the values of the facets it stands for. -/
def readTypes (i : Interpretation D) (t : IRI) (y : i.Data) : Prop :=
  if isUnknown t = true then ∃ s fs, unknown s fs = t ∧ ∀ f ∈ fs, facetHolds i s f y else i.datatypes t y

theorem readTypes_unknown (i : Interpretation D) (t : IRI) (fs : List Facet) (y : i.Data) :
    readTypes i (unknown t fs) y ↔ ∀ f ∈ fs, facetHolds i t f y := by
  rw [readTypes, ite_eq_left (isUnknown_unknown t fs)]
  constructor
  · rintro ⟨s, gs, h, hy⟩
    obtain ⟨rfl, rfl⟩ := unknown_inj h
    exact hy
  · exact fun hy => ⟨t, fs, rfl, hy⟩

theorem readTypes_known (i : Interpretation D) {t : IRI} (h : isUnknown t = false) (y : i.Data) :
    readTypes i t y ↔ i.datatypes t y := by
  simp [readTypes, h]

theorem literal_known : isUnknown literalDatatype = false := by decide

/-- No built-in datatype has a name that `read` gives. -/
def Free (D : DatatypeMap) : Prop := ∀ t, D.builtin t → isUnknown t = false

/-- `i` with the unknown datatypes of the reading. -/
def readInterp (hD : Free D) (i : Interpretation D) : Interpretation D :=
  { i with
    datatypes := readTypes i
    literalDatatypeExt := fun y => (readTypes_known i literal_known y).mpr (i.literalDatatypeExt y)
    datatypeAgreement := fun t ht y => (readTypes_known i (hD t ht) y).trans (i.datatypeAgreement t ht y) }

variable (hD : Free D) (i : Interpretation D)

private theorem and_type_holds (a : DataRange) (t : IRI) (y : i.Data) :
    dataHolds (readInterp hD i) y (.intersection a (.datatype t)) ↔
      dataHolds (readInterp hD i) y a ∧ readTypes i t y := Iff.rfl

theorem read_holds (d : DataRange) (h : avoids d = true) (y : i.Data) :
    dataHolds (readInterp hD i) y (read d) ↔ dataHolds i y d := by
  induction d with
  | datatype t => exact readTypes_known i (by simpa [avoids] using h) y
  | complement d ih => exact not_congr (ih h)
  | intersection a b iha ihb =>
    simp only [avoids, Bool.and_eq_true] at h
    exact and_congr (iha h.1) (ihb h.2)
  | union a b iha ihb =>
    simp only [avoids, Bool.and_eq_true] at h
    exact or_congr (iha h.1) (ihb h.2)
  | oneOf ls => exact Iff.rfl
  | restriction t fs =>
    have ht : isUnknown t = false := by simpa [avoids] using h
    have hk : ∀ gs : List Facet, dataHolds (readInterp hD i) y (.restriction t gs) ↔ dataHolds i y (.restriction t gs) :=
      fun gs => and_congr (readTypes_known i ht y) Iff.rfl
    simp only [read]
    split
    · exact hk fs
    · have hknown : ∀ gs : List Facet, dataHolds (readInterp hD i) y
          (match gs with
            | [] => .datatype t
            | good => .restriction t good) ↔ i.datatypes t y ∧ ∀ f ∈ gs, facetHolds i t f y
        | [] => (readTypes_known i ht y).trans ⟨fun h => ⟨h, fun _ hf => nomatch hf⟩, And.left⟩
        | g :: gs => hk (g :: gs)
      refine (and_type_holds hD i _ _ y).trans ((and_congr (hknown _) (readTypes_unknown i t _ y)).trans ?_)
      show _ ↔ i.datatypes t y ∧ ∀ f ∈ fs, facetHolds i t f y
      simp only [List.mem_filter]
      constructor
      · rintro ⟨⟨hty, hg⟩, hb⟩
        refine ⟨hty, fun f hf => ?_⟩
        cases ha : allowed t f with
        | true => exact hg f ⟨hf, ha⟩
        | false => exact hb f ⟨hf, by simp [ha]⟩
      · exact fun ⟨hty, hf⟩ => ⟨⟨hty, fun f h => hf f h.1⟩, fun f h => hf f h.1⟩

/-! ## Classes, axioms, rules -/

private theorem atLeast_congr {α : Type} {p q : α → Prop} (n : Nat) (h : ∀ y, p y ↔ q y) :
    AtLeast n p ↔ AtLeast n q := by
  rw [funext fun y => propext (h y)]

theorem mapClass_holds (c : ClassExpr) (h : ∀ d ∈ classRanges c, avoids d = true) (x : i.Object) :
    classHolds (readInterp hD i) x (mapClass read c) ↔ classHolds i x c := by
  induction c generalizing x with
  | complement c ih => exact not_congr (ih h x)
  | intersection a b iha ihb =>
    simp only [classRanges, List.mem_append] at h
    exact and_congr (iha (fun d hd => h d (.inl hd)) x) (ihb (fun d hd => h d (.inr hd)) x)
  | union a b iha ihb =>
    simp only [classRanges, List.mem_append] at h
    exact or_congr (iha (fun d hd => h d (.inl hd)) x) (ihb (fun d hd => h d (.inr hd)) x)
  | objectSome r c ih => exact exists_congr fun y => and_congr Iff.rfl (ih h y)
  | objectAll r c ih => exact forall_congr' fun y => imp_congr Iff.rfl (ih h y)
  | objectMin n r c ih => exact atLeast_congr n fun y => and_congr Iff.rfl (ih h y)
  | objectMax n r c ih => exact not_congr (atLeast_congr (n + 1) fun y => and_congr Iff.rfl (ih h y))
  | objectExact n r c ih =>
    exact and_congr (atLeast_congr n fun y => and_congr Iff.rfl (ih h y))
      (not_congr (atLeast_congr (n + 1) fun y => and_congr Iff.rfl (ih h y)))
  | dataSome r d =>
    exact exists_congr fun y => and_congr Iff.rfl (read_holds hD i d (h d (by simp [classRanges])) y)
  | dataAll r d =>
    exact forall_congr' fun y => imp_congr Iff.rfl (read_holds hD i d (h d (by simp [classRanges])) y)
  | dataMin n r d =>
    exact atLeast_congr n fun y => and_congr Iff.rfl (read_holds hD i d (h d (by simp [classRanges])) y)
  | dataMax n r d =>
    exact not_congr (atLeast_congr (n + 1) fun y =>
      and_congr Iff.rfl (read_holds hD i d (h d (by simp [classRanges])) y))
  | dataExact n r d =>
    have hy := fun y => and_congr (Iff.rfl (a := i.dataProperties r x y))
      (read_holds hD i d (h d (by simp [classRanges])) y)
    exact and_congr (atLeast_congr n hy) (not_congr (atLeast_congr (n + 1) hy))
  | _ => exact Iff.rfl

private theorem rolePath_read : ∀ (rs : List ObjectProperty) (x y : i.Object),
    rolePath (readInterp hD i) rs x y ↔ rolePath i rs x y
  | [], _, _ => Iff.rfl
  | _ :: rs, _, y => exists_congr fun z => and_congr Iff.rfl (rolePath_read rs z y)

theorem mapAxiom_holds (ax : Axiom) (h : ∀ d ∈ axiomRanges ax, avoids d = true) :
    axiomHolds (readInterp hD i) (mapAxiom read ax) ↔ axiomHolds i ax := by
  have hlist : ∀ cs : List ClassExpr, (∀ d ∈ cs.flatMap classRanges, avoids d = true) → ∀ c ∈ cs, ∀ x,
      classHolds (readInterp hD i) x (mapClass read c) ↔ classHolds i x c := fun cs hcs c hc x =>
    mapClass_holds hD i c (fun d hd => hcs d (List.mem_flatMap.mpr ⟨c, hc, hd⟩)) x
  have hpair : ∀ cs : List ClassExpr, (∀ d ∈ cs.flatMap classRanges, avoids d = true) →
      ((cs.map (mapClass read)).Pairwise (fun a b => ∀ x : i.Object,
          ¬ (classHolds (readInterp hD i) x a ∧ classHolds (readInterp hD i) x b)) ↔
        cs.Pairwise (fun a b => ∀ x : i.Object, ¬ (classHolds i x a ∧ classHolds i x b))) := fun cs hcs => by
    rw [List.pairwise_map]
    exact List.Pairwise.iff_of_mem fun ha hb =>
      forall_congr' fun x => not_congr (and_congr (hlist cs hcs _ ha x) (hlist cs hcs _ hb x))
  cases ax with
  | subClassOf a b =>
    simp only [axiomRanges, List.mem_append] at h
    exact forall_congr' fun x => imp_congr (mapClass_holds hD i a (fun d hd => h d (.inl hd)) x)
      (mapClass_holds hD i b (fun d hd => h d (.inr hd)) x)
  | equivalentClasses cs =>
    simp only [mapAxiom, axiomHolds, List.forall_mem_map]
    exact forall_congr' fun a => forall_congr' fun ha => forall_congr' fun b => forall_congr' fun hb =>
      forall_congr' fun x => iff_congr (hlist cs h a ha x) (hlist cs h b hb x)
  | disjointClasses cs => exact hpair cs h
  | disjointUnion t cs =>
    refine and_congr (forall_congr' fun x => iff_congr Iff.rfl ?_) (hpair cs h)
    constructor
    · rintro ⟨_, hm, hx⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      exact ⟨c, hc, (hlist cs h c hc x).mp hx⟩
    · exact fun ⟨c, hc, hx⟩ => ⟨_, List.mem_map_of_mem hc, (hlist cs h c hc x).mpr hx⟩
  | subObjectPropertyChain rs s =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (rolePath_read hD i rs x y) Iff.rfl
  | objectPropertyDomain r c =>
    exact forall_congr' fun x => forall_congr' fun _ => imp_congr Iff.rfl (mapClass_holds hD i c h x)
  | objectPropertyRange r c =>
    exact forall_congr' fun _ => forall_congr' fun y => imp_congr Iff.rfl (mapClass_holds hD i c h y)
  | dataPropertyDomain r c =>
    exact forall_congr' fun x => forall_congr' fun _ => imp_congr Iff.rfl (mapClass_holds hD i c h x)
  | dataPropertyRange r d =>
    exact forall_congr' fun _ => forall_congr' fun y =>
      imp_congr Iff.rfl (read_holds hD i d (h d (by simp [axiomRanges])) y)
  | datatypeDefinition t d =>
    exact forall_congr' fun y => iff_congr (read_holds hD i (.datatype t) (h _ (by simp [axiomRanges])) y)
      (read_holds hD i d (h d (by simp [axiomRanges])) y)
  | hasKey c rs ds =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (mapClass_holds hD i c h x) (imp_congr (mapClass_holds hD i c h y) Iff.rfl)
  | classAssertion c a => exact mapClass_holds hD i c h _
  | _ => exact Iff.rfl

/-- The document does not use the names that `read` gives. -/
def Avoids (o : Ontology) : Prop := ∀ ax ∈ o, ∀ d ∈ axiomRanges ax, avoids d = true

theorem models_read {o : Ontology} (h : Avoids o) :
    models (readInterp hD i) (o.map (mapAxiom read)) ↔ models i o := by
  refine exists_congr fun assign => ?_
  simp only [satisfies, List.forall_mem_map]
  exact forall_congr' fun ax => forall_congr' fun hax =>
    mapAxiom_holds hD (i.withAnonymous assign) ax (h ax hax)

/-- What the reading of a document entails, the document entails. -/
theorem entails_of_read (hD : Free D) {o q : Ontology} (ho : Avoids o) (hq : Avoids q)
    (h : Entails D (o.map (mapAxiom read)) (q.map (mapAxiom read))) : Entails D o q := fun i hi =>
  (models_read hD i hq).mp (h _ ((models_read hD i ho).mpr hi))

/-- A document whose reading is inconsistent is inconsistent. -/
theorem satisfiable_read (hD : Free D) {o : Ontology} (ho : Avoids o) (h : Satisfiable D o) :
    Satisfiable D (o.map (mapAxiom read)) :=
  let ⟨i, hi⟩ := h
  ⟨readInterp hD i, (models_read hD i ho).mpr hi⟩

/-! ## Documents with rules -/

section Rules

variable {bSem : BuiltinSemantics D} (hB : ∀ (i : Interpretation D) b xs, bSem (readInterp hD i) b xs ↔ bSem i b xs)

private theorem evalIArg_read (σI : IRI → i.Object) (x : IArg) :
    evalIArg (readInterp hD i) σI x = evalIArg i σI x := by
  cases x <;> rfl

private theorem evalDArg_read (σD : IRI → i.Data) (x : DArg) :
    evalDArg (readInterp hD i) σD x = evalDArg i σD x := by
  cases x <;> rfl

include hB in
theorem mapAtom_holds (a : SWRLAtom) (h : ∀ d ∈ atomRanges a, avoids d = true) (σI : IRI → i.Object)
    (σD : IRI → i.Data) :
    atomHolds bSem (readInterp hD i) σI σD (mapAtom read a) ↔ atomHolds bSem i σI σD a := by
  cases a with
  | classAtom c x =>
    simp only [mapAtom, atomHolds, evalIArg_read]
    exact mapClass_holds hD i c h _
  | dataRangeAtom d x =>
    simp only [mapAtom, atomHolds, evalDArg_read]
    exact read_holds hD i d (h d (by simp [atomRanges])) _
  | builtinAtom b args =>
    simp only [mapAtom, atomHolds]
    rw [show evalDArg (readInterp hD i) σD = evalDArg i σD from funext (evalDArg_read hD i σD)]
    exact hB i b _
  | objectPropertyAtom r x y => simp only [mapAtom, atomHolds, evalIArg_read]; exact Iff.rfl
  | dataPropertyAtom p x y => simp only [mapAtom, atomHolds, evalIArg_read, evalDArg_read]; exact Iff.rfl
  | sameIndividualAtom x y | differentIndividualsAtom x y =>
    simp only [mapAtom, atomHolds, evalIArg_read]
    exact Iff.rfl

private theorem mapAtom_iVars (a : SWRLAtom) : (mapAtom read a).iVars = a.iVars := by
  cases a <;> rfl

private theorem mapRule_iVars (r : SWRLRule) : (mapRule read r).iVars = r.iVars := by
  simp only [SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars, mapRule, List.flatMap_map, mapAtom_iVars]

/-- The rules do not use the names that `read` gives. -/
def RulesAvoid (rules : List SWRLRule) : Prop := ∀ r ∈ rules, ∀ d ∈ ruleRanges r, avoids d = true

include hB in
theorem mapRule_holds {N : List IRI} (r : SWRLRule) (h : ∀ d ∈ ruleRanges r, avoids d = true) :
    satisfiesDLSafeRule bSem N (readInterp hD i) (mapRule read r) ↔ satisfiesDLSafeRule bSem N i r := by
  have hb : ∀ a ∈ r.body, ∀ σI σD,
      atomHolds bSem (readInterp hD i) σI σD (mapAtom read a) ↔ atomHolds bSem i σI σD a := fun a ha =>
    mapAtom_holds hD i hB a fun d hd => h d (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, ha, hd⟩))
  have hh : ∀ a ∈ r.head, ∀ σI σD,
      atomHolds bSem (readInterp hD i) σI σD (mapAtom read a) ↔ atomHolds bSem i σI σD a := fun a ha =>
    mapAtom_holds hD i hB a fun d hd => h d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hd⟩))
  simp only [satisfiesDLSafeRule, mapRule_iVars]
  refine forall_congr' fun σI => forall_congr' fun σD => imp_congr Iff.rfl (imp_congr ?_ ?_)
  · simp only [mapRule, List.forall_mem_map]
    exact forall_congr' fun a => forall_congr' fun ha => hb a ha σI σD
  · simp only [mapRule, List.forall_mem_map]
    exact forall_congr' fun a => forall_congr' fun ha => hh a ha σI σD

include hB in
theorem modelsWithRules_read {N : List IRI} {o : Ontology} {rules : List SWRLRule} (h : Avoids o)
    (hr : RulesAvoid rules) :
    modelsWithRules bSem N (readInterp hD i) (o.map (mapAxiom read)) (rules.map (mapRule read)) ↔
      modelsWithRules bSem N i o rules := by
  refine exists_congr fun assign => and_congr ?_ ?_
  · simp only [satisfies, List.forall_mem_map]
    exact forall_congr' fun ax => forall_congr' fun hax =>
      mapAxiom_holds hD (i.withAnonymous assign) ax (h ax hax)
  · simp only [List.forall_mem_map]
    exact forall_congr' fun r => forall_congr' fun hrm =>
      mapRule_holds hD (i.withAnonymous assign) hB r (hr r hrm)

include hB in
/-- What the reading of a document with rules entails, the document entails. -/
theorem entailsWithRules_of_read {N : List IRI} {o q : Ontology} {rules : List SWRLRule} (ho : Avoids o)
    (hr : RulesAvoid rules) (hq : Avoids q)
    (h : EntailsWithRules D bSem N (o.map (mapAxiom read)) (rules.map (mapRule read)) (q.map (mapAxiom read))) :
    EntailsWithRules D bSem N o rules q := fun i hi =>
  (models_read hD i hq).mp (h _ ((modelsWithRules_read hD i hB ho hr).mpr hi))

include hB in
/-- A document with rules whose reading is inconsistent is inconsistent. -/
theorem satisfiableWithRules_read {N : List IRI} {o : Ontology} {rules : List SWRLRule} (ho : Avoids o)
    (hr : RulesAvoid rules) (h : SatisfiableWithRules D bSem N o rules) :
    SatisfiableWithRules D bSem N (o.map (mapAxiom read)) (rules.map (mapRule read)) :=
  let ⟨i, hi⟩ := h
  ⟨readInterp hD i, (modelsWithRules_read hD i hB ho hr).mpr hi⟩

end Rules

/-! ## The datatype maps of OWL 2 -/

private theorem lookup_unknown {t : IRI} (hu : isUnknown t = true) : ∀ l : List (IRI × IntegerBounds),
    (l.all fun p => !isUnknown p.1) = true → l.lookup t = none
  | [], _ => rfl
  | (s, b) :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have : (t == s) = false := beq_eq_false_iff_ne.mpr fun e => by simp [← e, hu] at h
    rw [List.lookup_cons, this]
    exact lookup_unknown hu l h.2

theorem free_standard : Free datatypeMap := by
  intro t ht
  replace ht : (findDatatype t).isSome = true := ht
  cases hu : isUnknown t with
  | false => rfl
  | true =>
    have hne : ∀ s : String, isUnknown s = false → t ≠ s := fun s hs e => by simp [← e, hu] at hs
    have hb : integerBounds t = none := lookup_unknown hu _ (by decide)
    simp only [findDatatype, hb, Option.map_none] at ht
    repeat (rw [ite_eq_right (hne _ (by decide))] at ht)
    cases ht

theorem free_real : Free realDatatypeMap := free_standard

/-- What the reading of a document entails, the document entails, under the official semantics of OWL 2 and SWRL. -/
theorem entailsWithRules_of_read_real {N : List IRI} {o q : Ontology} {rules : List SWRLRule} (ho : Avoids o)
    (hr : RulesAvoid rules) (hq : Avoids q)
    (h : EntailsWithRules realDatatypeMap realBuiltinSem N (o.map (mapAxiom read)) (rules.map (mapRule read))
      (q.map (mapAxiom read))) : EntailsWithRules realDatatypeMap realBuiltinSem N o rules q :=
  entailsWithRules_of_read free_real (fun i b xs => realBuiltinSem_datatypes_irrel i _ _ _ b xs) ho hr hq h

/-! ## A valid document is its own reading -/

theorem read_of_valid (d : DataRange) (h : invalid d = []) : read d = d := by
  induction d with
  | complement d ih => simp only [read, ih h]
  | intersection a b iha ihb =>
    simp only [invalid, List.append_eq_nil_iff] at h
    simp only [read, iha h.1, ihb h.2]
  | union a b iha ihb =>
    simp only [invalid, List.append_eq_nil_iff] at h
    simp only [read, iha h.1, ihb h.2]
  | restriction t fs =>
    have : fs.all (allowed t) = true := by
      simpa [invalid, List.filter_eq_nil_iff] using h
    simp [read, this]
  | _ => rfl

private theorem map_id {α : Type} {f : α → α} {l : List α} (h : ∀ a ∈ l, f a = a) : l.map f = l :=
  (List.map_congr_left h).trans (List.map_id' l)

theorem mapClass_of_valid (c : ClassExpr) (h : ∀ d ∈ classRanges c, invalid d = []) : mapClass read c = c := by
  induction c with
  | intersection a b iha ihb | union a b iha ihb =>
    simp only [classRanges, List.mem_append] at h
    simp only [mapClass, iha fun d hd => h d (.inl hd), ihb fun d hd => h d (.inr hd)]
  | complement c ih | objectSome r c ih | objectAll r c ih | objectMin n r c ih | objectMax n r c ih
  | objectExact n r c ih => simp only [mapClass, ih h]
  | dataSome r d | dataAll r d | dataMin n r d | dataMax n r d | dataExact n r d =>
    simp only [mapClass, read_of_valid d (h d (by simp [classRanges]))]
  | _ => rfl

/-- An axiom that OWL 2 allows stays as it is. -/
theorem mapAxiom_of_valid (ax : Axiom) (h : ∀ d ∈ axiomRanges ax, invalid d = []) : mapAxiom read ax = ax := by
  have hlist : ∀ cs : List ClassExpr, (∀ d ∈ cs.flatMap classRanges, invalid d = []) →
      cs.map (mapClass read) = cs := fun cs hcs =>
    map_id fun c hc => mapClass_of_valid c fun d hd => hcs d (List.mem_flatMap.mpr ⟨c, hc, hd⟩)
  cases ax with
  | subClassOf a b =>
    simp only [axiomRanges, List.mem_append] at h
    simp only [mapAxiom, mapClass_of_valid a fun d hd => h d (.inl hd), mapClass_of_valid b fun d hd => h d (.inr hd)]
  | equivalentClasses cs | disjointClasses cs | disjointUnion t cs => simp only [mapAxiom, hlist cs h]
  | objectPropertyDomain r c | objectPropertyRange r c | dataPropertyDomain r c | hasKey c rs ds
  | classAssertion c a => simp only [mapAxiom, mapClass_of_valid c h]
  | dataPropertyRange r d | datatypeDefinition t d =>
    simp only [mapAxiom, read_of_valid d (h d (by simp [axiomRanges]))]
  | _ => rfl

end Sabrina.OWL2.InvalidRestrictions
