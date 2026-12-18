import Sabrina.Semantics.Rules.SWRLBuiltins
import Sabrina.Semantics.OWL2.RealTransfer

/-! # Relabeling data values

`i.relabelData π` reads every data property value through an involution `π` of the data domain:
`r(x, z)` holds when `r(x, π z)` held in `i`. Classes, object properties, individuals, datatypes
and literal values are those of `i`.

An axiom, class expression or rule tests data values only against its *data atoms*
(`Axiom.dataAtoms`, `SWRLRule.dataAtoms`): the data ranges of its data restrictions, range
axioms and data range atoms, and `DataOneOf(l)` for each literal `l` it names. When `π` keeps
membership in each of them (`DataInvariant`), the relabeled interpretation satisfies exactly
what `i` satisfies (`axiomHolds_relabel`, `modelsWithRules_relabel`); built-in atoms need the
same of their built-in (`BuiltinInvariant`).

The use: a transposition of two data elements in the same cell of the data atoms moves a data
property value from one to the other in a model, keeping it a model.
-/

namespace Sabrina.OWL2

open Sabrina.OWL2.SWRL

variable {d : DatatypeMap}

/-- `i` with every data property value read through `π`. -/
abbrev Interpretation.relabelData (i : Interpretation d) (π : i.Data → i.Data) :
    Interpretation d :=
  { i with
    dataProperties := fun r x z => i.dataProperties r x (π z)
    topDataExt := fun x z => i.topDataExt x (π z)
    bottomDataExt := fun x z => i.bottomDataExt x (π z) }

/-! ## 1. Data atoms -/

/-- The data ranges a class expression tests values against; a `DataHasValue` literal `l` is
    `DataOneOf(l)`. -/
def ClassExpr.dataAtoms : ClassExpr → List DataRange
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ => []
  | .complement c => c.dataAtoms
  | .intersection a b | .union a b => a.dataAtoms ++ b.dataAtoms
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c
  | .objectExact _ _ c => c.dataAtoms
  | .dataSome _ t | .dataAll _ t | .dataMin _ _ t | .dataMax _ _ t | .dataExact _ _ t => [t]
  | .dataValue _ l => [.oneOf [l]]

/-- The data ranges an axiom tests values against. A datatype definition relates two data
    ranges without data properties, so it has none. -/
def Axiom.dataAtoms : Axiom → List DataRange
  | .subClassOf a b => a.dataAtoms ++ b.dataAtoms
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
    cs.flatMap ClassExpr.dataAtoms
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .hasKey c _ _ | .classAssertion c _ => c.dataAtoms
  | .dataPropertyRange _ t => [t]
  | .dataAssertion _ _ l | .negativeDataAssertion _ _ l => [.oneOf [l]]
  | _ => []

def Ontology.dataAtoms (o : Ontology) : List DataRange := o.flatMap Axiom.dataAtoms

def SWRL.DArg.dataAtoms : DArg → List DataRange
  | .lit l => [.oneOf [l]]
  | .var _ => []

def SWRL.SWRLAtom.dataAtoms : SWRLAtom → List DataRange
  | .classAtom c _ => c.dataAtoms
  | .dataRangeAtom t a => t :: a.dataAtoms
  | .dataPropertyAtom _ _ b => b.dataAtoms
  | .builtinAtom _ args => args.flatMap DArg.dataAtoms
  | _ => []

def SWRL.SWRLRule.dataAtoms (r : SWRLRule) : List DataRange :=
  (r.body ++ r.head).flatMap SWRLAtom.dataAtoms

/-- `π` keeps membership in `t`. -/
def DataInvariant (i : Interpretation d) (π : i.Data → i.Data) (t : DataRange) : Prop :=
  ∀ z, dataHolds i (π z) t ↔ dataHolds i z t

/-- `π` keeps the built-in atom `b(args)` under every assignment. -/
def BuiltinInvariant (bSem : BuiltinSemantics d) (i : Interpretation d) (π : i.Data → i.Data)
    (b : IRI) (args : List DArg) : Prop :=
  ∀ σ : IRI → i.Data,
    bSem i b (args.map (evalDArg i fun v => π (σ v))) ↔ bSem i b (args.map (evalDArg i σ))

/-! ## 2. Class expressions and axioms -/

private theorem mem_append_left' {α : Type} {P : α → Prop} {l₁ l₂ : List α}
    (h : ∀ a ∈ l₁ ++ l₂, P a) : ∀ a ∈ l₁, P a := fun a ha => h a (List.mem_append_left _ ha)

private theorem mem_append_right' {α : Type} {P : α → Prop} {l₁ l₂ : List α}
    (h : ∀ a ∈ l₁ ++ l₂, P a) : ∀ a ∈ l₂, P a := fun a ha => h a (List.mem_append_right _ ha)


section Relabel

variable (i : Interpretation d) (π : i.Data → i.Data) (hπ : ∀ z, π (π z) = z)

theorem dataHolds_relabel (y : i.Data) (t : DataRange) :
    dataHolds (i.relabelData π) y t ↔ dataHolds i y t := by
  induction t with
  | datatype _ | oneOf _ | restriction _ _ => exact Iff.rfl
  | complement _ ih => exact not_congr ih
  | intersection _ _ ia ib => exact and_congr ia ib
  | union _ _ ia ib => exact or_congr ia ib

theorem literalValue_of_invariant {l : Literal} (h : DataInvariant i π (.oneOf [l])) :
    π (i.literalValue l) = i.literalValue l := by
  have := (h (i.literalValue l)).mpr ⟨l, List.mem_singleton_self l, rfl⟩
  obtain ⟨l', hl', he⟩ := this
  rw [List.mem_singleton.mp hl'] at he
  exact he.symm

include hπ

private theorem pi_inj {y z : i.Data} (h : π y = π z) : y = z := by
  rw [← hπ y, ← hπ z, h]

private theorem exists_pi (P : i.Data → Prop) : (∃ z, P (π z)) ↔ ∃ y, P y :=
  ⟨fun ⟨_, hz⟩ => ⟨_, hz⟩, fun ⟨y, hy⟩ => ⟨π y, (hπ y).symm ▸ hy⟩⟩

private theorem forall_pi (P : i.Data → Prop) : (∀ z, P (π z)) ↔ ∀ y, P y :=
  ⟨fun h y => hπ y ▸ h (π y), fun h _ => h _⟩

omit hπ in
private theorem atLeast_congr {α : Type} {p q : α → Prop} (h : ∀ a, p a ↔ q a) (n : Nat) :
    AtLeast n p ↔ AtLeast n q := by
  have : p = q := funext fun a => propext (h a)
  subst this; exact Iff.rfl

private theorem dataCount_relabel {r : IRI} {t : DataRange} (ht : DataInvariant i π t)
    (x : i.Object) (n : Nat) :
    AtLeast n (fun z => (i.relabelData π).dataProperties r x z ∧
      dataHolds (i.relabelData π) z t) ↔
      AtLeast n (fun y => i.dataProperties r x y ∧ dataHolds i y t) := by
  rw [atLeast_map_iff π (pi_inj i π hπ) (fun y => i.dataProperties r x y ∧ dataHolds i y t)
    (fun y _ => ⟨π y, hπ y⟩)]
  exact atLeast_congr (fun z => and_congr Iff.rfl
    ((dataHolds_relabel i π z t).trans (ht z).symm)) n

theorem classHolds_relabel : ∀ (c : ClassExpr), (∀ t ∈ c.dataAtoms, DataInvariant i π t) →
    ∀ x, classHolds (i.relabelData π) x c ↔ classHolds i x c
  | .named _, _, _ | .oneOf _, _, _ | .objectValue _ _, _, _ | .objectSelf _, _, _ => Iff.rfl
  | .complement c, h, x => not_congr (classHolds_relabel c h x)
  | .intersection a b, h, x =>
    and_congr (classHolds_relabel a (mem_append_left' h) x)
      (classHolds_relabel b (mem_append_right' h) x)
  | .union a b, h, x =>
    or_congr (classHolds_relabel a (mem_append_left' h) x)
      (classHolds_relabel b (mem_append_right' h) x)
  | .objectSome r c, h, x => exists_congr fun y => and_congr Iff.rfl (classHolds_relabel c h y)
  | .objectAll r c, h, x => forall_congr' fun y => imp_congr Iff.rfl (classHolds_relabel c h y)
  | .objectMin n r c, h, x =>
    atLeast_congr (fun y => and_congr Iff.rfl (classHolds_relabel c h y)) n
  | .objectMax n r c, h, x =>
    not_congr (atLeast_congr (fun y => and_congr Iff.rfl (classHolds_relabel c h y)) _)
  | .objectExact n r c, h, x =>
    and_congr (atLeast_congr (fun y => and_congr Iff.rfl (classHolds_relabel c h y)) _)
      (not_congr (atLeast_congr (fun y => and_congr Iff.rfl (classHolds_relabel c h y)) _))
  | .dataSome r t, h, x => by
    have ht := h t (List.mem_singleton_self t)
    refine (exists_congr fun z => and_congr Iff.rfl
      ((dataHolds_relabel i π z t).trans (ht z).symm)).trans ?_
    exact exists_pi i π hπ fun y => i.dataProperties r x y ∧ dataHolds i y t
  | .dataAll r t, h, x => by
    have ht := h t (List.mem_singleton_self t)
    refine (forall_congr' fun z => imp_congr Iff.rfl
      ((dataHolds_relabel i π z t).trans (ht z).symm)).trans ?_
    exact forall_pi i π hπ fun y => i.dataProperties r x y → dataHolds i y t
  | .dataValue r l, h, x => by
    have hl := literalValue_of_invariant i π (h _ (List.mem_singleton_self _))
    show i.dataProperties r x (π (i.literalValue l)) ↔ _
    rw [hl]; rfl
  | .dataMin n r t, h, x => dataCount_relabel i π hπ (h t (List.mem_singleton_self t)) x n
  | .dataMax n r t, h, x =>
    not_congr (dataCount_relabel i π hπ (h t (List.mem_singleton_self t)) x _)
  | .dataExact n r t, h, x =>
    and_congr (dataCount_relabel i π hπ (h t (List.mem_singleton_self t)) x _)
      (not_congr (dataCount_relabel i π hπ (h t (List.mem_singleton_self t)) x _))

omit hπ in
private theorem pairwise_congr' {α : Type} {l : List α} {R S : α → α → Prop}
    (h : ∀ a ∈ l, ∀ b ∈ l, R a b ↔ S a b) : l.Pairwise R ↔ l.Pairwise S :=
  ⟨fun hp => hp.imp_of_mem fun ha hb hr => (h _ ha _ hb).mp hr,
   fun hp => hp.imp_of_mem fun ha hb hr => (h _ ha _ hb).mpr hr⟩

omit hπ in
private theorem flatMap_inv {cs : List ClassExpr}
    (h : ∀ t ∈ cs.flatMap ClassExpr.dataAtoms, DataInvariant i π t) :
    ∀ c ∈ cs, ∀ t ∈ c.dataAtoms, DataInvariant i π t :=
  fun c hc t ht => h t (List.mem_flatMap.mpr ⟨c, hc, ht⟩)

omit hπ in
private theorem rolePath_relabel : ∀ (rs : List ObjectProperty) (x y : i.Object),
    rolePath (i.relabelData π) rs x y ↔ rolePath i rs x y
  | [], _, _ => Iff.rfl
  | _ :: rs, _, y => exists_congr fun z => and_congr Iff.rfl (rolePath_relabel rs z y)

theorem axiomHolds_relabel (ax : Axiom) (h : ∀ t ∈ ax.dataAtoms, DataInvariant i π t) :
    axiomHolds (i.relabelData π) ax ↔ axiomHolds i ax := by
  have cls := classHolds_relabel i π hπ
  have fa := forall_pi i π hπ
  cases ax with
  | subClassOf a b =>
    exact forall_congr' fun x =>
      imp_congr (cls a (mem_append_left' h) x) (cls b (mem_append_right' h) x)
  | equivalentClasses cs =>
    have hm := flatMap_inv i π h
    exact forall₂_congr fun a ha => forall₂_congr fun b hb => forall_congr' fun x =>
      iff_congr (cls a (hm a ha) x) (cls b (hm b hb) x)
  | disjointClasses cs =>
    have hm := flatMap_inv i π h
    exact pairwise_congr' fun a ha b hb => forall_congr' fun x =>
      not_congr (and_congr (cls a (hm a ha) x) (cls b (hm b hb) x))
  | disjointUnion hd cs =>
    have hm := flatMap_inv i π h
    refine and_congr (forall_congr' fun x => iff_congr Iff.rfl ?_)
      (pairwise_congr' fun a ha b hb => forall_congr' fun x =>
        not_congr (and_congr (cls a (hm a ha) x) (cls b (hm b hb) x)))
    exact ⟨fun ⟨c, hc, hx⟩ => ⟨c, hc, (cls c (hm c hc) x).mp hx⟩,
           fun ⟨c, hc, hx⟩ => ⟨c, hc, (cls c (hm c hc) x).mpr hx⟩⟩
  | objectPropertyDomain r c =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr Iff.rfl (cls c h x)
  | objectPropertyRange r c =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr Iff.rfl (cls c h y)
  | subDataProperty r s =>
    exact forall_congr' fun x => fa fun y => i.dataProperties r x y → i.dataProperties s x y
  | equivalentDataProperties rs =>
    exact forall₂_congr fun r _ => forall₂_congr fun s _ => forall_congr' fun x =>
      fa fun y => i.dataProperties r x y ↔ i.dataProperties s x y
  | disjointDataProperties rs =>
    exact pairwise_congr' fun r _ s _ => forall_congr' fun x =>
      fa fun y => ¬ (i.dataProperties r x y ∧ i.dataProperties s x y)
  | dataPropertyDomain r c =>
    exact forall_congr' fun x => (forall_congr' fun z => imp_congr Iff.rfl (cls c h x)).trans
      (fa fun y => i.dataProperties r x y → classHolds i x c)
  | dataPropertyRange r t =>
    have ht := h t (List.mem_singleton_self t)
    refine forall_congr' fun x => (forall_congr' fun z => imp_congr Iff.rfl ?_).trans
      (fa fun y => i.dataProperties r x y → dataHolds i y t)
    exact (dataHolds_relabel i π z t).trans (ht z).symm
  | functionalDataProperty r =>
    refine forall_congr' fun x => ⟨fun H y z h1 h2 => ?_, fun H y z h1 h2 => pi_inj i π hπ (H _ _ h1 h2)⟩
    have he := H (π y) (π z) (by show i.dataProperties r x (π (π y)); rwa [hπ])
      (by show i.dataProperties r x (π (π z)); rwa [hπ])
    rw [← hπ y, ← hπ z, he]
  | datatypeDefinition dt t =>
    exact forall_congr' fun y => iff_congr Iff.rfl (dataHolds_relabel i π y t)
  | hasKey c os ds =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (cls c h x) (imp_congr (cls c h y) (imp_congr Iff.rfl (imp_congr Iff.rfl
        (imp_congr Iff.rfl (imp_congr (forall₂_congr fun r _ =>
          exists_pi i π hπ fun z => i.dataProperties r x z ∧ i.dataProperties r y z) Iff.rfl)))))
  | classAssertion c a => exact cls c h _
  | dataAssertion r a l =>
    have hl := literalValue_of_invariant i π (h _ (List.mem_singleton_self _))
    show i.dataProperties r _ (π (i.literalValue l)) ↔ _
    rw [hl]; rfl
  | negativeDataAssertion r a l =>
    have hl := literalValue_of_invariant i π (h _ (List.mem_singleton_self _))
    show ¬ i.dataProperties r _ (π (i.literalValue l)) ↔ _
    rw [hl]; rfl
  | subObjectPropertyChain rs t =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (rolePath_relabel i π rs x y) Iff.rfl
  | _ => exact Iff.rfl

theorem satisfies_relabel {o : Ontology} (h : ∀ t ∈ o.dataAtoms, DataInvariant i π t) :
    satisfies (i.relabelData π) o ↔ satisfies i o :=
  forall₂_congr fun ax hax => axiomHolds_relabel i π hπ ax fun t ht =>
    h t (List.mem_flatMap.mpr ⟨ax, hax, ht⟩)

end Relabel

/-! ## 3. Rules -/

theorem dataHolds_withAnonymous' (i : Interpretation d) (assign : String → String → i.Object)
    (y : i.Data) (t : DataRange) : dataHolds (i.withAnonymous assign) y t ↔ dataHolds i y t := by
  induction t with
  | datatype _ | oneOf _ | restriction _ _ => exact Iff.rfl
  | complement _ ih => exact not_congr ih
  | intersection _ _ ia ib => exact and_congr ia ib
  | union _ _ ia ib => exact or_congr ia ib

theorem dataInvariant_withAnonymous (i : Interpretation d) (π : i.Data → i.Data)
    (assign : String → String → i.Object) (t : DataRange) :
    DataInvariant (i.withAnonymous assign) π t ↔ DataInvariant i π t :=
  forall_congr' fun z => iff_congr
    ((dataHolds_withAnonymous' i assign _ t).trans Iff.rfl)
    (dataHolds_withAnonymous' i assign z t)

section Rules

variable (bSem : BuiltinSemantics d) (i : Interpretation d) (π : i.Data → i.Data)
  (hπ : ∀ z, π (π z) = z)

theorem evalDArg_relabel {σ : IRI → i.Data} (a : DArg)
    (h : ∀ t ∈ a.dataAtoms, DataInvariant i π t) :
    evalDArg i (fun v => π (σ v)) a = π (evalDArg i σ a) := by
  cases a with
  | var v => rfl
  | lit l => exact (literalValue_of_invariant i π (h _ (List.mem_singleton_self _))).symm

include hπ in
/-- An atom holds in the relabeled interpretation under `σ` iff it holds in `i` under `π ∘ σ`. -/
theorem atomHolds_relabel
    (hb : ∀ b xs, bSem (i.relabelData π) b xs ↔ bSem i b xs)
    (σI : IRI → i.Object) (σ : IRI → i.Data) (a : SWRLAtom)
    (ha : ∀ t ∈ a.dataAtoms, DataInvariant i π t)
    (hbi : ∀ b args, a = .builtinAtom b args → BuiltinInvariant bSem i π b args) :
    atomHolds bSem (i.relabelData π) σI σ a ↔ atomHolds bSem i σI (fun v => π (σ v)) a := by
  cases a with
  | classAtom c x => exact classHolds_relabel i π hπ c ha _
  | dataRangeAtom t x =>
    show dataHolds (i.relabelData π) (evalDArg i σ x) t ↔
      dataHolds i (evalDArg i (fun v => π (σ v)) x) t
    rw [dataHolds_relabel, evalDArg_relabel i π x fun t' ht' => ha t' (List.mem_cons_of_mem _ ht')]
    exact (ha t (List.mem_cons_self ..) _).symm
  | objectPropertyAtom r x y => cases r <;> exact Iff.rfl
  | dataPropertyAtom p x y =>
    show i.dataProperties p (evalIArg i σI x) (π (evalDArg i σ y)) ↔
      i.dataProperties p (evalIArg i σI x) (evalDArg i (fun v => π (σ v)) y)
    rw [evalDArg_relabel i π y ha]
  | sameIndividualAtom x y => exact Iff.rfl
  | differentIndividualsAtom x y => exact Iff.rfl
  | builtinAtom b args =>
    exact (hb b _).trans (hbi b args rfl σ).symm

include hπ in
theorem satisfiesDLSafeRule_relabel (N : List IRI)
    (hb : ∀ b xs, bSem (i.relabelData π) b xs ↔ bSem i b xs) (r : SWRLRule)
    (hr : ∀ t ∈ r.dataAtoms, DataInvariant i π t)
    (hbi : ∀ a ∈ r.body ++ r.head, ∀ b args, a = .builtinAtom b args →
      BuiltinInvariant bSem i π b args) :
    satisfiesDLSafeRule bSem N i r → satisfiesDLSafeRule bSem N (i.relabelData π) r := by
  intro hi σI σ hv hbody a ha
  have hat : ∀ a ∈ r.body ++ r.head, ∀ t ∈ a.dataAtoms, DataInvariant i π t :=
    fun a ha t ht => hr t (List.mem_flatMap.mpr ⟨a, ha, ht⟩)
  have hiff := fun a (ha : a ∈ r.body ++ r.head) =>
    atomHolds_relabel bSem i π hπ hb σI σ a (hat a ha) (hbi a ha)
  refine (hiff a (List.mem_append_right _ ha)).mpr
    (hi σI (fun v => π (σ v)) hv (fun a' ha' => ?_) a ha)
  exact (hiff a' (List.mem_append_left _ ha')).mp (hbody a' ha')

/-- `i` with the anonymous individuals assigned by `assign` satisfies `o` and the rules. -/
def ModelsWithRulesAt (N : List IRI) (i : Interpretation d) (assign : String → String → i.Object)
    (o : Ontology) (rules : List SWRLRule) : Prop :=
  satisfies (i.withAnonymous assign) o ∧
    ∀ r ∈ rules, satisfiesDLSafeRule bSem N (i.withAnonymous assign) r

include hπ in
/-- **Relabeling keeps a model**, with the same anonymous individuals. -/
theorem modelsWithRulesAt_relabel (N : List IRI) {o : Ontology} {rules : List SWRLRule}
    (hb : ∀ (j : Interpretation d) (π' : j.Data → j.Data) b xs,
      bSem (j.relabelData π') b xs ↔ bSem j b xs)
    (ho : ∀ t ∈ o.dataAtoms, DataInvariant i π t)
    (hr : ∀ r ∈ rules, ∀ t ∈ r.dataAtoms, DataInvariant i π t)
    (assign : String → String → i.Object)
    (hbi : ∀ r ∈ rules, ∀ a ∈ r.body ++ r.head, ∀ b args, a = .builtinAtom b args →
      BuiltinInvariant bSem (i.withAnonymous assign) π b args) :
    ModelsWithRulesAt bSem N i assign o rules →
      ModelsWithRulesAt bSem N (i.relabelData π) assign o rules := by
  rintro ⟨hs, hrl⟩
  refine ⟨?_, fun r hrm => ?_⟩
  · exact (satisfies_relabel (i.withAnonymous assign) π hπ
      fun t ht => (dataInvariant_withAnonymous i π assign t).mpr (ho t ht)).mpr hs
  · exact satisfiesDLSafeRule_relabel bSem (i.withAnonymous assign) π hπ N
      (hb (i.withAnonymous assign) π) r
      (fun t ht => (dataInvariant_withAnonymous i π assign t).mpr (hr r hrm t ht))
      (fun a ha b args he => hbi r hrm a ha b args he) (hrl r hrm)

end Rules

/-- `realBuiltinSem` does not read data properties. -/
theorem realBuiltinSem_relabel (j : Interpretation Datatypes.realDatatypeMap) (π : j.Data → j.Data)
    (b : IRI) (xs : List j.Data) :
    realBuiltinSem (j.relabelData π) b xs ↔ realBuiltinSem j b xs :=
  realBuiltinSem_dataProps_irrel j _ _ _ b xs

/-! ## 4. Built-ins kept by every injective relabeling -/

/-- A built-in atom that an involution keeps once it keeps the atom's data ranges: a comparison
    with a literal that `builtinToDataRange?` turns into a data range, `swrlb:equal` or
    `swrlb:notEqual` on any arguments, or any built-in on literals only. -/
def SWRL.builtinRelabelSafe (b : IRI) : List DArg → Bool
  | args => (builtinToDataRange? b args).isSome || b == swrlb "equal" || b == swrlb "notEqual" ||
    args.all fun a => match a with | .lit _ => true | .var _ => false

/-- The data range of a built-in atom (`builtinToDataRange?`), if any. -/
def SWRL.SWRLAtom.builtinRanges : SWRLAtom → List DataRange
  | .builtinAtom b args => match builtinToDataRange? b args with
    | some (_, t) => [t]
    | none => []
  | _ => []

def SWRL.SWRLAtom.relabelSafe : SWRLAtom → Bool
  | .builtinAtom b args => builtinRelabelSafe b args
  | _ => true

def SWRL.SWRLRule.relabelSafe (r : SWRLRule) : Bool := (r.body ++ r.head).all SWRLAtom.relabelSafe

/-- Every data range a relabeling has to keep for `o` with `rules`. -/
def relabelAtoms (o : Ontology) (rules : List SWRLRule) : List DataRange :=
  o.dataAtoms ++ rules.flatMap fun r =>
    r.dataAtoms ++ (r.body ++ r.head).flatMap SWRLAtom.builtinRanges

private theorem map_evalDArg_relabel {d : DatatypeMap} (i : Interpretation d)
    (π : i.Data → i.Data) (σ : IRI → i.Data) :
    ∀ (args : List DArg), (∀ t ∈ args.flatMap DArg.dataAtoms, DataInvariant i π t) →
      args.map (evalDArg i fun v => π (σ v)) = (args.map (evalDArg i σ)).map π
  | [], _ => rfl
  | a :: args, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨evalDArg_relabel i π a fun t ht => h t (List.mem_append_left _ ht),
      map_evalDArg_relabel i π σ args fun t ht => h t (List.mem_append_right _ ht)⟩

private theorem map_evalDArg_lits {d : DatatypeMap} (i : Interpretation d)
    (σ σ' : IRI → i.Data) :
    ∀ (args : List DArg), (args.all fun a => match a with | .lit _ => true | .var _ => false) →
      args.map (evalDArg i σ') = args.map (evalDArg i σ)
  | [], _ => rfl
  | .lit _ :: args, h => by
    simp only [List.all_cons, Bool.true_and] at h
    simp only [List.map_cons, map_evalDArg_lits i σ σ' args h]; rfl
  | .var _ :: _, h => by simp at h

private theorem realBuiltinSem_eq_map (i : Interpretation Datatypes.realDatatypeMap)
    (π : i.Data → i.Data) (hinj : ∀ {y z}, π y = π z → y = z) {b : IRI}
    (hb : b = swrlb "equal" ∨ b = swrlb "notEqual") (xs : List i.Data) :
    realBuiltinSem i b (xs.map π) ↔ realBuiltinSem i b xs := by
  have hne : (swrlb "notEqual" == swrlb "equal") = false := by decide
  rcases hb with rfl | rfl <;> rcases xs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;>
    simp [realBuiltinSem, hne] <;>
    first
    | exact ⟨hinj, fun h => h ▸ rfl⟩
    | exact not_congr ⟨hinj, fun h => h ▸ rfl⟩

/-- A relabel-safe built-in atom is kept by an involution that keeps its data ranges. -/
theorem builtinInvariant_of_safe (i : Interpretation Datatypes.realDatatypeMap)
    (π : i.Data → i.Data) (hπ : ∀ z, π (π z) = z) {b : IRI} {args : List DArg}
    (hs : builtinRelabelSafe b args = true)
    (hl : ∀ t ∈ args.flatMap DArg.dataAtoms, DataInvariant i π t)
    (hr : ∀ t ∈ (SWRLAtom.builtinAtom b args).builtinRanges, DataInvariant i π t) :
    BuiltinInvariant realBuiltinSem i π b args := by
  intro σ
  have hinj : ∀ {y z}, π y = π z → y = z := fun {y z} h => by rw [← hπ y, ← hπ z, h]
  simp only [builtinRelabelSafe, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with ((hs | hs) | hs) | hs
  · obtain ⟨⟨v, t⟩, he⟩ := Option.isSome_iff_exists.mp hs
    have ht := hr t (by simp [SWRLAtom.builtinRanges, he])
    have h1 := builtinToDataRange_real_iff i (fun _ => Classical.choice i.objectNonempty)
      (fun v => π (σ v)) he
    have h2 := builtinToDataRange_real_iff i (fun _ => Classical.choice i.objectNonempty) σ he
    exact h1.trans ((ht (σ v)).trans h2.symm)
  · rw [map_evalDArg_relabel i π σ args hl]; exact realBuiltinSem_eq_map i π hinj (.inl hs) _
  · rw [map_evalDArg_relabel i π σ args hl]; exact realBuiltinSem_eq_map i π hinj (.inr hs) _
  · rw [map_evalDArg_lits i σ _ args hs]

/-! ## 5. Swapping two data elements -/

open Classical in
/-- The transposition of `a` and `b`. -/
noncomputable def swapData {α : Type} (a b : α) (z : α) : α :=
  if z = a then b else if z = b then a else z

theorem swapData_invol {α : Type} (a b z : α) : swapData a b (swapData a b z) = z := by
  classical
  unfold swapData
  by_cases ha : z = a
  · subst ha; by_cases hb : b = z <;> simp [hb]
  · by_cases hb : z = b
    · subst hb; simp [ha]
    · simp [ha, hb]

theorem swapData_left {α : Type} (a b : α) : swapData a b a = b := by
  classical simp [swapData]

theorem dataInvariant_swap {d : DatatypeMap} (i : Interpretation d) {a b : i.Data} {t : DataRange}
    (h : dataHolds i a t ↔ dataHolds i b t) : DataInvariant i (swapData a b) t := by
  classical
  intro z
  unfold swapData
  by_cases ha : z = a
  · subst ha; simp only [↓reduceIte]; exact h.symm
  · by_cases hb : z = b
    · subst hb; simp only [ha, ↓reduceIte]; exact h
    · simp only [ha, hb, ↓reduceIte]

/-- **Value swap.** In a model of `o` with relabel-safe rules, two data elements that agree on
    every data atom of `o` and the rules can trade places: the relabeled interpretation is again
    a model with the same anonymous individuals, and a property value `y` becomes the value `e`. -/
theorem modelsWithRules_swap (N : List IRI) {o : Ontology} {rules : List SWRLRule}
    (hsafe : ∀ r ∈ rules, r.relabelSafe = true)
    (i : Interpretation Datatypes.realDatatypeMap) (y e : i.Data)
    (hU : ∀ t ∈ relabelAtoms o rules, dataHolds i y t ↔ dataHolds i e t)
    (assign : String → String → i.Object)
    (hm : ModelsWithRulesAt realBuiltinSem N i assign o rules) :
    ModelsWithRulesAt realBuiltinSem N (i.relabelData (swapData y e)) assign o rules ∧
      ∀ p x, (i.relabelData (swapData y e)).dataProperties p x e ↔ i.dataProperties p x y := by
  have hinv : ∀ t ∈ relabelAtoms o rules, DataInvariant i (swapData y e) t :=
    fun t ht => dataInvariant_swap i (hU t ht)
  have hrA : ∀ r ∈ rules, ∀ t ∈ r.dataAtoms, DataInvariant i (swapData y e) t :=
    fun r hr t ht => hinv t (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨r, hr, List.mem_append_left _ ht⟩))
  refine ⟨modelsWithRulesAt_relabel realBuiltinSem i _ (swapData_invol y e) N
    (fun j π' b xs => realBuiltinSem_relabel j π' b xs)
    (fun t ht => hinv t (List.mem_append_left _ ht)) hrA assign ?_ hm, ?_⟩
  · intro r hr a ha b args he
    subst he
    have hs : builtinRelabelSafe b args = true := by
      have := List.all_eq_true.mp (hsafe r hr) _ ha
      simpa [SWRLAtom.relabelSafe] using this
    refine builtinInvariant_of_safe (i.withAnonymous assign) _ (swapData_invol y e) hs
      (fun t ht => ?_) (fun t ht => ?_)
    · exact (dataInvariant_withAnonymous i _ assign t).mpr
        (hrA r hr t (List.mem_flatMap.mpr ⟨_, ha, by simpa [SWRLAtom.dataAtoms] using ht⟩))
    · exact (dataInvariant_withAnonymous i _ assign t).mpr
        (hinv t (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨r, hr, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, ha, ht⟩)⟩)))
  · intro p x
    show i.dataProperties p x (swapData y e e) ↔ _
    classical
    by_cases hye : e = y
    · subst hye; simp [swapData]
    · simp [swapData, hye]

end Sabrina.OWL2
