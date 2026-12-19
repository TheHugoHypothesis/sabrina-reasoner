import Sabrina.Frontend.Preprocess.RoleAbsorption

/-!
# P-ABS2: Binary absorption

Following Steigmiller, Glimm, and Liebig ("Reasoning with Nominal Schemas through Absorption",
JAR 2014, §3), binary absorption rewrites conjunctive GCIs into left-folded binary trigger
axioms `A ⊓ B ⊑ C` so that two premise labels jointly fire the consequence without branching
on inactive general axioms.

Rewritten shapes (in `Axiom`, without extending the trusted syntax):

* `SubClassOf(lhs, rhs)` where `lhs` flattens nested intersections into conjuncts partitioned
  into positive trigger premises (`named`, `oneOf`, `objectValue`, `objectSelf`, `dataValue`)
  and remaining conjuncts `neg`: whenever `pos.length ≥ 2` and `(pos.length ≥ 3 ∨ !neg.isEmpty)`,
  each `d ∈ neg` is shifted to the RHS as a negated disjunct (`¬d`, or `e` when `d = ¬e`), and
  `pos = [p₀, p₁, …, pₘ₋₁]` is left-folded into binary triggers using fresh helper classes
  `urn:sabrina:binabs:<k>` for `m ≥ 3`.
* `EquivalentClasses([X, e])` and `EquivalentClasses([e, X])` with named `X` and `e` eligible
  above: split into `SubClassOf(X, e)` and the binarized reverse triggers for `SubClassOf(e, X)`.

If any axiom in the input already mentions `binAbsorbPrefix`, the ontology is returned unchanged.
-/

namespace Sabrina.OWL2.BinaryAbsorption

open Sabrina.OWL2
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.RoleAbsorption

def binAbsorbPrefix : String := "urn:sabrina:binabs:"

def binAbsorbName (k : Nat) : IRI := binAbsorbPrefix ++ Nat.repr k

def usesBinAbsorbPrefix (s : IRI) : Bool :=
  s.startsWith binAbsorbPrefix

theorem binAbsorbName_inj {j k : Nat} (h : binAbsorbName j = binAbsorbName k) : j = k :=
  Nat.repr_injective ((String.append_right_inj binAbsorbPrefix).mp h)

theorem binAbsorbName_startsWith (k : Nat) : (binAbsorbName k).startsWith binAbsorbPrefix = true := by
  simp [binAbsorbName]

private theorem not_prefix_thing_of_head_u {pre : String} (hhead : pre.toList.head? = some 'u') :
    ¬ pre.toList <+: thing.toList := by
  intro ⟨t, ht⟩
  cases hpl : pre.toList with
  | nil => rw [hpl] at hhead; cases hhead
  | cons c cs =>
    rw [hpl] at hhead ht
    injection hhead with hc
    subst hc
    have hthing : thing.toList.head? = some 'h' := by decide
    rw [← ht] at hthing
    cases hthing

private theorem not_prefix_nothing_of_head_u {pre : String} (hhead : pre.toList.head? = some 'u') :
    ¬ pre.toList <+: nothing.toList := by
  intro ⟨t, ht⟩
  cases hpl : pre.toList with
  | nil => rw [hpl] at hhead; cases hhead
  | cons c cs =>
    rw [hpl] at hhead ht
    injection hhead with hc
    subst hc
    have hnothing : nothing.toList.head? = some 'h' := by decide
    rw [← ht] at hnothing
    cases hnothing

theorem thing_beq_binAbsorbName_false (k : Nat) : (thing == binAbsorbName k) = false := by
  cases hc : (thing == binAbsorbName k)
  · rfl
  · exfalso
    have heq : thing = binAbsorbName k := beq_iff_eq.mp hc
    have hp : binAbsorbPrefix.toList <+: thing.toList := by
      rw [heq]
      exact ⟨(Nat.repr k).toList, by simp [binAbsorbName, String.toList_append]⟩
    exact not_prefix_thing_of_head_u (by decide) hp

theorem nothing_beq_binAbsorbName_false (k : Nat) : (nothing == binAbsorbName k) = false := by
  cases hc : (nothing == binAbsorbName k)
  · rfl
  · exfalso
    have heq : nothing = binAbsorbName k := beq_iff_eq.mp hc
    have hp : binAbsorbPrefix.toList <+: nothing.toList := by
      rw [heq]
      exact ⟨(Nat.repr k).toList, by simp [binAbsorbName, String.toList_append]⟩
    exact not_prefix_nothing_of_head_u (by decide) hp

/-! ### Trigger classification and RHS shifting -/

/-- Positive atomic, nominal, self, and data-value premises that can trigger a binary rule
    directly from node labels without branching. -/
def isTriggerPremise : ClassExpr → Bool
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ | .dataValue _ _ => true
  | _ => false

/-- Negated conjuncts that can safely shift to the RHS without introducing new quantifiers,
    cardinalities, or negated disjunctions. -/
def isShiftedNeg : ClassExpr → Bool
  | .complement _ => true
  | _ => false

/-- Conjoin a non-empty list of kept conjuncts back into one `ClassExpr`. -/
def foldConj : List ClassExpr → ClassExpr
  | [] => .named thing
  | [c] => c
  | c :: cs => .intersection c (foldConj cs)

theorem classHolds_foldConj {D : DatatypeMap} (i : Interpretation D) (x : i.Object)
    (cs : List ClassExpr) :
    classHolds i x (foldConj cs) ↔ ∀ c ∈ cs, classHolds i x c := by
  induction cs with
  | nil => simp [foldConj, classHolds, i.thingExt]
  | cons c cs ih =>
    cases cs with
    | nil => simp [foldConj]
    | cons d ds =>
      simp only [foldConj, classHolds, ih, List.mem_cons]
      exact ⟨fun ⟨hc, hcs⟩ e he => he.elim (fun h => h ▸ hc) (hcs e),
        fun h => ⟨h c (.inl rfl), fun e he => h e (.inr he)⟩⟩

theorem exprUsesPrefix_foldConj {pre : String} (hthing : thing.startsWith pre = false)
    {cs : List ClassExpr} (hcs : ∀ c ∈ cs, exprUsesPrefix pre c = false) :
    exprUsesPrefix pre (foldConj cs) = false := by
  induction cs with
  | nil => simpa [foldConj, exprUsesPrefix] using hthing
  | cons c cs ih =>
    cases cs with
    | nil => exact hcs c (by simp)
    | cons d ds =>
      simp only [foldConj, exprUsesPrefix, Bool.or_eq_false_iff]
      exact ⟨hcs c (by simp), ih fun e he => hcs e (by simp [he])⟩

/-- Split a class expression's flattened conjuncts into `(pos, neg, keep)`:
    positive trigger premises, shifted complements, and all other conjuncts kept on the LHS. -/
def splitConjuncts (e : ClassExpr) : List ClassExpr × List ClassExpr × List ClassExpr :=
  let cs := conjunctsOf e
  let pos := cs.filter isTriggerPremise
  let rest := cs.filter (fun c => !isTriggerPremise c)
  let neg := rest.filter isShiftedNeg
  let keep := rest.filter (fun c => !isShiftedNeg c)
  (pos, neg, keep)

/-- Trigger premise list handed to `binarizeChain`: `pos`, followed by `foldConj keep` when
    non-empty. -/
def triggerPremises (e : ClassExpr) : List ClassExpr :=
  let (pos, _, keep) := splitConjuncts e
  if keep.isEmpty then pos else pos ++ [foldConj keep]

theorem triggerPremises_length_ge (e : ClassExpr) :
    (splitConjuncts e).1.length ≤ (triggerPremises e).length := by
  unfold triggerPremises
  rcases h : splitConjuncts e with ⟨pos, neg, keep⟩
  dsimp only
  split <;> simp

theorem triggerPremises_usesPrefix {pre : String} (hthing : thing.startsWith pre = false)
    {e : ClassExpr} (he : exprUsesPrefix pre e = false) :
    ∀ p ∈ triggerPremises e, exprUsesPrefix pre p = false := by
  unfold triggerPremises splitConjuncts
  intro p hp
  dsimp only at hp
  split at hp
  · exact usesPrefix_of_mem_conjunctsOf (List.mem_filter.mp hp).1 he
  · rcases List.mem_append.mp hp with hp' | hp'
    · exact usesPrefix_of_mem_conjunctsOf (List.mem_filter.mp hp').1 he
    · rw [List.mem_singleton.mp hp']
      apply exprUsesPrefix_foldConj hthing
      intro c hc
      exact usesPrefix_of_mem_conjunctsOf (List.mem_filter.mp (List.mem_filter.mp hc).1).1 he

theorem splitConjuncts_neg_usesPrefix {pre : String}
    {e : ClassExpr} (he : exprUsesPrefix pre e = false) :
    ∀ d ∈ (splitConjuncts e).2.1, exprUsesPrefix pre d = false := by
  intro d hd
  unfold splitConjuncts at hd
  exact usesPrefix_of_mem_conjunctsOf (List.mem_filter.mp (List.mem_filter.mp hd).1).1 he

/-- Negate a non-trigger conjunct moved to the RHS, eliminating a leading complement. -/
def negateDisj : ClassExpr → ClassExpr
  | .complement e => e
  | e => .complement e

theorem classHolds_negateDisj {D : DatatypeMap} (i : Interpretation D) (x : i.Object)
    (d : ClassExpr) :
    classHolds i x (negateDisj d) ↔ ¬ classHolds i x d := by
  cases d with
  | complement e => simp [negateDisj, classHolds]
  | _ => simp [negateDisj, classHolds]

theorem exprUsesPrefix_negateDisj {pre : String} {d : ClassExpr}
    (h : exprUsesPrefix pre d = false) :
    exprUsesPrefix pre (negateDisj d) = false := by
  cases d with
  | complement e => exact h
  | _ => exact h

/-- Append negated conjuncts as disjuncts on the RHS. -/
def addNegatedConjuncts (rhs : ClassExpr) : List ClassExpr → ClassExpr
  | [] => rhs
  | d :: ds => addNegatedConjuncts (.union rhs (negateDisj d)) ds

theorem classHolds_addNegatedConjuncts {D : DatatypeMap} (i : Interpretation D) (x : i.Object)
    (rhs : ClassExpr) (ds : List ClassExpr) :
    classHolds i x (addNegatedConjuncts rhs ds) ↔
      classHolds i x rhs ∨ ∃ d ∈ ds, ¬ classHolds i x d := by
  induction ds generalizing rhs with
  | nil => simp [addNegatedConjuncts]
  | cons d ds ih =>
    simp only [addNegatedConjuncts, ih, classHolds, classHolds_negateDisj, List.mem_cons]
    constructor
    · rintro ((hr | hnd) | ⟨d', hd', hnd'⟩)
      · exact .inl hr
      · exact .inr ⟨d, .inl rfl, hnd⟩
      · exact .inr ⟨d', .inr hd', hnd'⟩
    · rintro (hr | ⟨d', rfl | hd', hnd'⟩)
      · exact .inl (.inl hr)
      · exact .inl (.inr hnd')
      · exact .inr ⟨d', hd', hnd'⟩

theorem exprUsesPrefix_addNegatedConjuncts {pre : String} {rhs : ClassExpr} {ds : List ClassExpr}
    (hr : exprUsesPrefix pre rhs = false) (hds : ∀ d ∈ ds, exprUsesPrefix pre d = false) :
    exprUsesPrefix pre (addNegatedConjuncts rhs ds) = false := by
  induction ds generalizing rhs with
  | nil => exact hr
  | cons d ds ih =>
    apply ih
    · simp [exprUsesPrefix, hr, exprUsesPrefix_negateDisj (hds d (by simp))]
    · exact fun d' hd' => hds d' (by simp [hd'])

theorem classHolds_iff_forall_conjunctsOf {D : DatatypeMap} (i : Interpretation D) (x : i.Object)
    (e : ClassExpr) :
    classHolds i x e ↔ ∀ c ∈ conjunctsOf e, classHolds i x c := by
  induction e with
  | intersection a b iha ihb =>
    simp only [classHolds, conjunctsOf, List.mem_append, iha, ihb]
    exact ⟨fun ⟨ha, hb⟩ c hc => hc.elim (ha c) (hb c),
      fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩⟩
  | _ => simp [conjunctsOf]

theorem classHolds_iff_splitConjuncts {D : DatatypeMap} (i : Interpretation D) (x : i.Object)
    (e : ClassExpr) :
    classHolds i x e ↔
      (∀ p ∈ triggerPremises e, classHolds i x p) ∧
      (∀ d ∈ (splitConjuncts e).2.1, classHolds i x d) := by
  rw [classHolds_iff_forall_conjunctsOf]
  unfold triggerPremises splitConjuncts
  dsimp only
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun d hd => h d (List.mem_filter.mp (List.mem_filter.mp hd).1).1⟩
    split at hp
    · exact h p (List.mem_filter.mp hp).1
    · rcases List.mem_append.mp hp with hp' | hp'
      · exact h p (List.mem_filter.mp hp').1
      · rw [List.mem_singleton.mp hp']
        exact (classHolds_foldConj i x _).mpr fun c hc =>
          h c (List.mem_filter.mp (List.mem_filter.mp hc).1).1
  · rintro ⟨hp, hn⟩ c hc
    by_cases ht : isTriggerPremise c = true
    · apply hp c
      split
      · exact List.mem_filter.mpr ⟨hc, ht⟩
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hc, ht⟩)
    · have hnt : (!isTriggerPremise c) = true := by simpa using ht
      have hrest : c ∈ (conjunctsOf e).filter (fun c => !isTriggerPremise c) :=
        List.mem_filter.mpr ⟨hc, hnt⟩
      by_cases hsh : isShiftedNeg c = true
      · exact hn c (List.mem_filter.mpr ⟨hrest, hsh⟩)
      · have hnsh : (!isShiftedNeg c) = true := by simpa using hsh
        have hkeep : c ∈ ((conjunctsOf e).filter (fun c => !isTriggerPremise c)).filter (fun c => !isShiftedNeg c) :=
          List.mem_filter.mpr ⟨hrest, hnsh⟩
        have hne : ((conjunctsOf e).filter (fun c => !isTriggerPremise c)).filter (fun c => !isShiftedNeg c) ≠ [] :=
          List.ne_nil_of_mem hkeep
        have hkemp : (((conjunctsOf e).filter (fun c => !isTriggerPremise c)).filter (fun c => !isShiftedNeg c)).isEmpty = false := by
          cases hkl : ((conjunctsOf e).filter (fun c => !isTriggerPremise c)).filter (fun c => !isShiftedNeg c) with
          | nil => exact absurd hkl hne
          | cons _ _ => rfl
        have hfold := hp (foldConj (((conjunctsOf e).filter (fun c => !isTriggerPremise c)).filter (fun c => !isShiftedNeg c))) (by
          rw [hkemp]; simp)
        exact (classHolds_foldConj i x _).mp hfold c hkeep

theorem subClass_split_iff {D : DatatypeMap} (i : Interpretation D)
    (lhs rhs : ClassExpr) :
    axiomHolds i (.subClassOf lhs rhs) ↔
      ∀ x, (∀ p ∈ triggerPremises lhs, classHolds i x p) →
        classHolds i x (addNegatedConjuncts rhs (splitConjuncts lhs).2.1) := by
  change (∀ x, classHolds i x lhs → classHolds i x rhs) ↔ _
  constructor
  · intro h x hpos
    rw [classHolds_addNegatedConjuncts]
    by_cases hneg : ∀ d ∈ (splitConjuncts lhs).2.1, classHolds i x d
    · exact .inl (h x ((classHolds_iff_splitConjuncts i x lhs).mpr ⟨hpos, hneg⟩))
    · exact .inr (by
        obtain ⟨d, hd⟩ := Classical.not_forall.mp hneg
        exact ⟨d, Classical.not_imp.mp hd⟩)
  · intro h x hlhs
    obtain ⟨hpos, hneg⟩ := (classHolds_iff_splitConjuncts i x lhs).mp hlhs
    rcases (classHolds_addNegatedConjuncts i x rhs _).mp (h x hpos) with hr | ⟨d, hd, hnd⟩
    · exact hr
    · exact absurd (hneg d hd) hnd

/-! ### Left-folded binary trigger chain -/

/-- Left-fold a list of at least two premise expressions into binary trigger axioms
    `p₀ ⊓ p₁ ⊑ Y₀`, `Y₀ ⊓ p₂ ⊑ Y₁`, …, `Yₘ₋₃ ⊓ pₘ₋₁ ⊑ rhs`, returning the emitted
    axioms and the next unused fresh index. -/
def binarizeChain (k : Nat) : List ClassExpr → ClassExpr → List Axiom × Nat
  | [a, b], rhs => ([.subClassOf (.intersection a b) rhs], k)
  | a :: b :: c :: rest, rhs =>
    let y := binAbsorbName k
    let (tail, k') := binarizeChain (k + 1) (.named y :: c :: rest) rhs
    (.subClassOf (.intersection a b) (.named y) :: tail, k')
  | _, _ => ([], k)
termination_by ps _ => ps.length

theorem binarizeChain_next_ge :
    ∀ (k : Nat) (ps : List ClassExpr) (rhs : ClassExpr), k ≤ (binarizeChain k ps rhs).2
  | k, [_, _], _ => by simp [binarizeChain]
  | k, a :: b :: c :: rest, rhs => by
    simp only [binarizeChain]
    have h := binarizeChain_next_ge (k + 1) (.named (binAbsorbName k) :: c :: rest) rhs
    omega
  | k, [], _ => by simp [binarizeChain]
  | k, [_], _ => by simp [binarizeChain]
termination_by _ ps _ => ps.length

theorem binarizeChain_not_uses_ge {j : Nat} :
    ∀ (k : Nat) (ps : List ClassExpr) (rhs : ClassExpr), (binarizeChain k ps rhs).2 ≤ j →
      (∀ p ∈ ps, exprUsesClass (binAbsorbName j) p = false) →
      exprUsesClass (binAbsorbName j) rhs = false →
      ∀ ax ∈ (binarizeChain k ps rhs).1, axiomUsesClass (binAbsorbName j) ax = false
  | k, [a, b], rhs, _, hps, hrhs, ax, hax => by
    simp only [binarizeChain, List.mem_singleton] at hax
    subst hax
    simp [axiomUsesClass, exprUsesClass, hps a (by simp), hps b (by simp), hrhs]
  | k, a :: b :: c :: rest, rhs, hge, hps, hrhs, ax, hax => by
    simp only [binarizeChain, List.mem_cons] at hax
    have hkge : k + 1 ≤ (binarizeChain (k + 1) (.named (binAbsorbName k) :: c :: rest) rhs).2 :=
      binarizeChain_next_ge _ _ _
    have hge' : (binarizeChain (k + 1) (.named (binAbsorbName k) :: c :: rest) rhs).2 ≤ j := by
      simpa [binarizeChain] using hge
    have hkj : (binAbsorbName k == binAbsorbName j) = false := by
      cases hc : (binAbsorbName k == binAbsorbName j)
      · rfl
      · exact absurd (binAbsorbName_inj (beq_iff_eq.mp hc)) (by omega)
    rcases hax with rfl | htail
    · simp [axiomUsesClass, exprUsesClass, hps a (by simp), hps b (by simp), hkj]
    · apply binarizeChain_not_uses_ge (k + 1) (.named (binAbsorbName k) :: c :: rest) rhs hge'
        ?_ hrhs ax htail
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp [exprUsesClass, hkj]
      · exact hps p (by simp [hp'])
  | _, [], _, _, _, _, _, hax => by simp [binarizeChain] at hax
  | _, [_], _, _, _, _, _, hax => by simp [binarizeChain] at hax
termination_by _ ps _ _ _ _ _ _ => ps.length

theorem binarizeChain_implies {D : DatatypeMap} (i : Interpretation D) :
    ∀ (k : Nat) (ps : List ClassExpr) (rhs : ClassExpr), 2 ≤ ps.length →
      (∀ ax ∈ (binarizeChain k ps rhs).1, axiomHolds i ax) →
      ∀ x, (∀ p ∈ ps, classHolds i x p) → classHolds i x rhs
  | k, [a, b], rhs, _, hs, x, hp => by
    have h0 := hs (.subClassOf (.intersection a b) rhs) (by simp [binarizeChain])
    exact h0 x ⟨hp a (by simp), hp b (by simp)⟩
  | k, a :: b :: c :: rest, rhs, _, hs, x, hp => by
    have h0 := hs (.subClassOf (.intersection a b) (.named (binAbsorbName k))) (by simp [binarizeChain])
    have hy : classHolds i x (.named (binAbsorbName k)) := h0 x ⟨hp a (by simp), hp b (by simp)⟩
    apply binarizeChain_implies i (k + 1) (.named (binAbsorbName k) :: c :: rest) rhs (by simp)
      (fun ax hax => hs ax (by simp [binarizeChain, hax])) x
    intro p hp'
    rcases List.mem_cons.mp hp' with rfl | hp''
    · exact hy
    · exact hp p (by simp [hp''])
  | _, [], _, hlen, _, _, _ => by simp at hlen
  | _, [_], _, hlen, _, _, _ => by simp at hlen
termination_by _ ps _ _ _ _ _ => ps.length

/-- Extending a model of `∀ x, (∀ p ∈ ps, p x) → rhs x` with definitions of the fresh
    binary-trigger helper classes yields a model of `(binarizeChain k ps rhs).1 ++ o`. -/
theorem binarizeChain_sat_iff {D : DatatypeMap} :
    ∀ (k : Nat) (ps : List ClassExpr) (rhs : ClassExpr) (o : Ontology),
      2 ≤ ps.length →
      (∀ j, k ≤ j → ∀ p ∈ ps, exprUsesClass (binAbsorbName j) p = false) →
      (∀ j, k ≤ j → exprUsesClass (binAbsorbName j) rhs = false) →
      (∀ j, k ≤ j → ∀ ax ∈ o, axiomUsesClass (binAbsorbName j) ax = false) →
      (Satisfiable D ((binarizeChain k ps rhs).1 ++ o) ↔
        ∃ i : Interpretation D,
          (∀ x, (∀ p ∈ ps, classHolds i x p) → classHolds i x rhs) ∧
          (∀ ax ∈ o, axiomHolds i ax))
  | k, [a, b], rhs, o, _, _, _, _ => by
    constructor
    · rintro ⟨i, assign, hs⟩
      let j := i.withAnonymous assign
      refine ⟨j, fun x hp => ?_, fun ax hax => hs ax (List.mem_append_right _ hax)⟩
      exact hs (.subClassOf (.intersection a b) rhs) (by simp [binarizeChain]) x
        ⟨hp a (by simp), hp b (by simp)⟩
    · rintro ⟨i, hchain, ho⟩
      refine ⟨i, satisfies_models fun ax hax => ?_⟩
      rcases List.mem_append.mp hax with hax | hax
      · simp only [binarizeChain, List.mem_singleton] at hax
        subst hax
        intro x ⟨ha, hb⟩
        exact hchain x fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> assumption
      · exact ho ax hax
  | k, a :: b :: c :: rest, rhs, o, _, hps, hrhs, ho => by
    let y := binAbsorbName k
    constructor
    · rintro ⟨i, assign, hs⟩
      let j := i.withAnonymous assign
      refine ⟨j, ?_, fun ax hax => hs ax (List.mem_append_right _ hax)⟩
      exact binarizeChain_implies j k (a :: b :: c :: rest) rhs (by simp)
        (fun ax hax => hs ax (List.mem_append_left _ hax))
    · rintro ⟨i, hchain, hoi⟩
      let P := fun x : i.Object => classHolds i x a ∧ classHolds i x b
      let iY := withClass i y (thing_beq_binAbsorbName_false k) (nothing_beq_binAbsorbName_false k) P
      have hkeep : ∀ e, exprUsesClass y e = false → ∀ x, classHolds iY x e ↔ classHolds i x e :=
        fun e he x => classHolds_withClass_of_not_uses i y _ _ P he x
      have hiY : ∀ x, classHolds iY x (.named y) ↔ P x :=
        fun x => classHolds_withClass_self i y _ _ P x
      have haY := hps k (Nat.le_refl k) a (by simp)
      have hbY := hps k (Nat.le_refl k) b (by simp)
      have hdefAx : axiomHolds iY (.subClassOf (.intersection a b) (.named y)) :=
        fun x ⟨ha, hb⟩ => (hiY x).mpr ⟨(hkeep a haY x).mp ha, (hkeep b hbY x).mp hb⟩
      have hih := (binarizeChain_sat_iff (D := D) (k + 1) (.named y :: c :: rest) rhs
        (.subClassOf (.intersection a b) (.named y) :: o) (by simp)
        (fun j hj p hp => by
          have hkj : (y == binAbsorbName j) = false := by
            cases hc : (y == binAbsorbName j)
            · rfl
            · exact absurd (binAbsorbName_inj (beq_iff_eq.mp hc)) (by omega)
          rcases List.mem_cons.mp hp with rfl | hp'
          · simp [exprUsesClass, hkj]
          · exact hps j (by omega) p (by simp [hp']))
        (fun j hj => hrhs j (by omega))
        (fun j hj ax hax => by
          have hkj : (y == binAbsorbName j) = false := by
            cases hc : (y == binAbsorbName j)
            · rfl
            · exact absurd (binAbsorbName_inj (beq_iff_eq.mp hc)) (by omega)
          rcases List.mem_cons.mp hax with rfl | hax'
          · simp [axiomUsesClass, exprUsesClass,
              hps j (by omega) a (by simp), hps j (by omega) b (by simp), hkj]
          · exact ho j (by omega) ax hax')).mpr
        ⟨iY, fun x hp => by
          have ⟨ha', hb'⟩ := (hiY x).mp (hp (.named y) (by simp))
          apply (hkeep rhs (hrhs k (Nat.le_refl k)) x).mpr
          apply hchain x
          intro p hp'
          simp only [List.mem_cons] at hp'
          rcases hp' with rfl | rfl | hp''
          · exact ha'
          · exact hb'
          · exact (hkeep p (hps k (Nat.le_refl k) p (by simp [hp''])) x).mp
              (hp p (by simp [hp'']))
        , fun ax hax => by
          rcases List.mem_cons.mp hax with rfl | hax'
          · exact hdefAx
          · exact (axiomHolds_withClass_of_not_uses i y _ _ P
              (ho k (Nat.le_refl k) ax hax')).mpr (hoi ax hax')⟩
      obtain ⟨m, assign, hm⟩ := hih
      refine ⟨m, assign, fun ax hax => ?_⟩
      simp only [binarizeChain, List.cons_append, List.mem_cons, List.mem_append] at hax
      rcases hax with rfl | htail | hoax
      · exact hm _ (List.mem_append_right _ (List.mem_cons_self ..))
      · exact hm _ (List.mem_append_left _ htail)
      · exact hm _ (List.mem_append_right _ (List.mem_cons_of_mem _ hoax))
  | _, [], _, _, hlen, _, _, _ => by simp at hlen
  | _, [_], _, _, hlen, _, _, _ => by simp at hlen
termination_by _ ps _ _ _ _ _ _ => ps.length

/-! ### Single-axiom and ontology rewrite -/

private theorem equivalentPair_holds {D : DatatypeMap} (i : Interpretation D) (a b : ClassExpr) :
    axiomHolds i (.equivalentClasses [a, b]) ↔
      axiomHolds i (.subClassOf a b) ∧ axiomHolds i (.subClassOf b a) := by
  constructor
  · intro h
    exact ⟨fun x => (h _ (by simp) _ (by simp) x).mp,
      fun x => (h _ (by simp) _ (by simp) x).mpr⟩
  · rintro ⟨hab, hba⟩ c hc e he x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc he
    rcases hc with rfl | rfl <;> rcases he with rfl | rfl
    · rfl
    · exact ⟨hab x, hba x⟩
    · exact ⟨hba x, hab x⟩
    · rfl

private theorem thing_startsWith_binAbsorbPrefix_false :
    thing.startsWith binAbsorbPrefix = false := by
  cases hc : thing.startsWith binAbsorbPrefix
  · rfl
  · exfalso
    exact not_prefix_thing_of_head_u (pre := binAbsorbPrefix) (by decide) (by simpa using hc)

/-- True if a class expression already mentions a fresh class introduced by `RoleAbsorption`. -/
private def exprUsesRoleAbsorb (e : ClassExpr) : Bool :=
  exprUsesPrefix absorbPrefix e || exprUsesPrefix subAbsorbBasePrefix e

/-- Eligible condition for P-ABS2 rewriting: at least two positive trigger premises, and either
    a negated conjunct to shift to the RHS or three or more positive trigger premises none of
    which already comes from `RoleAbsorption` (avoiding fresh intermediate bloat on role-absorbed
    definitions such as `uberon-base` and `mondo-base`). -/
private def shouldBinaryAbsorb (pos neg : List ClassExpr) : Bool :=
  2 ≤ pos.length && (!neg.isEmpty || (3 ≤ pos.length && !pos.any exprUsesRoleAbsorb))

/-- Rewrite one conjunctive inclusion or named equivalence into binary trigger axioms. -/
def binaryAbsorbAxiom? (k : Nat) : Axiom → Option (List Axiom × Nat)
  | .subClassOf lhs rhs =>
    let (pos, neg, _) := splitConjuncts lhs
    if shouldBinaryAbsorb pos neg then
      some (binarizeChain k (triggerPremises lhs) (addNegatedConjuncts rhs neg))
    else none
  | .equivalentClasses [.named x, e] =>
    let (pos, neg, _) := splitConjuncts e
    if shouldBinaryAbsorb pos neg then
      let (trig, k') := binarizeChain k (triggerPremises e) (addNegatedConjuncts (.named x) neg)
      some (.subClassOf (.named x) e :: trig, k')
    else none
  | .equivalentClasses [e, .named x] =>
    let (pos, neg, _) := splitConjuncts e
    if shouldBinaryAbsorb pos neg then
      let (trig, k') := binarizeChain k (triggerPremises e) (addNegatedConjuncts (.named x) neg)
      some (.subClassOf (.named x) e :: trig, k')
    else none
  | _ => none

theorem binaryAbsorbAxiom_next_ge {k : Nat} {ax : Axiom} {axs : List Axiom} {k' : Nat}
    (h : binaryAbsorbAxiom? k ax = some (axs, k')) : k ≤ k' := by
  unfold binaryAbsorbAxiom? at h
  split at h
  · rename_i lhs rhs
    dsimp only at h; split at h
    · simp only [Option.some.injEq] at h
      have hge := binarizeChain_next_ge k (triggerPremises lhs)
        (addNegatedConjuncts rhs (splitConjuncts lhs).2.1)
      rw [h] at hge; exact hge
    · cases h
  · rename_i x e
    dsimp only at h; split at h
    · simp only [Option.some.injEq] at h
      have hge := binarizeChain_next_ge k (triggerPremises e)
        (addNegatedConjuncts (.named x) (splitConjuncts e).2.1)
      have hsnd := congrArg Prod.snd h
      dsimp only at hsnd
      rw [hsnd] at hge; exact hge
    · cases h
  · rename_i e x _
    dsimp only at h; split at h
    · simp only [Option.some.injEq] at h
      have hge := binarizeChain_next_ge k (triggerPremises e)
        (addNegatedConjuncts (.named x) (splitConjuncts e).2.1)
      have hsnd := congrArg Prod.snd h
      dsimp only at hsnd
      rw [hsnd] at hge; exact hge
    · cases h
  · cases h

theorem binaryAbsorbAxiom_not_uses_ge {j k k' : Nat} {ax : Axiom} {axs : List Axiom}
    (h : binaryAbsorbAxiom? k ax = some (axs, k')) (hge : k' ≤ j)
    (hax : axiomUsesPrefix binAbsorbPrefix ax = false) :
    ∀ a ∈ axs, axiomUsesClass (binAbsorbName j) a = false := by
  have hpref := binAbsorbName_startsWith j
  have htr : ∀ e, exprUsesPrefix binAbsorbPrefix e = false →
      ∀ p ∈ triggerPremises e, exprUsesClass (binAbsorbName j) p = false := fun e he p hp =>
    exprUsesClass_of_prefix hpref
      (triggerPremises_usesPrefix thing_startsWith_binAbsorbPrefix_false he p hp)
  unfold binaryAbsorbAxiom? at h
  split at h
  · rename_i lhs rhs
    dsimp only at h; split at h
    · simp only [Option.some.injEq] at h
      have haxs : axs = (binarizeChain k (triggerPremises lhs)
          (addNegatedConjuncts rhs (splitConjuncts lhs).2.1)).1 :=
        (congrArg Prod.fst h).symm
      subst haxs
      simp only [axiomUsesPrefix, Bool.or_eq_false_iff] at hax
      have hge' : (binarizeChain k (triggerPremises lhs)
          (addNegatedConjuncts rhs (splitConjuncts lhs).2.1)).2 ≤ j := by
        rw [h]; exact hge
      have hrhsP : exprUsesPrefix binAbsorbPrefix
          (addNegatedConjuncts rhs (splitConjuncts lhs).2.1) = false :=
        exprUsesPrefix_addNegatedConjuncts hax.2 (splitConjuncts_neg_usesPrefix hax.1)
      exact binarizeChain_not_uses_ge k _ _ hge' (htr lhs hax.1) (exprUsesClass_of_prefix hpref hrhsP)
    · cases h
  · rename_i x e
    dsimp only at h; split at h
    · simp only [Option.some.injEq] at h
      rcases hprod : binarizeChain k (triggerPremises e)
          (addNegatedConjuncts (.named x) (splitConjuncts e).2.1) with ⟨trig, k2⟩
      rw [hprod] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [axiomUsesPrefix, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_false_iff] at hax
      intro a ha
      rcases List.mem_cons.mp ha with rfl | htail
      · simp [axiomUsesClass, exprUsesClass_of_prefix hpref hax.1,
          exprUsesClass_of_prefix hpref hax.2]
      · have hrhsP : exprUsesPrefix binAbsorbPrefix
            (addNegatedConjuncts (.named x) (splitConjuncts e).2.1) = false :=
          exprUsesPrefix_addNegatedConjuncts hax.1 (splitConjuncts_neg_usesPrefix hax.2)
        have htail' : a ∈ (binarizeChain k (triggerPremises e)
            (addNegatedConjuncts (.named x) (splitConjuncts e).2.1)).1 := by
          rw [hprod]; exact htail
        have hge' : (binarizeChain k (triggerPremises e)
            (addNegatedConjuncts (.named x) (splitConjuncts e).2.1)).2 ≤ j := by
          rw [hprod]; exact hge
        exact binarizeChain_not_uses_ge k _ _ hge' (htr e hax.2)
          (exprUsesClass_of_prefix hpref hrhsP) a htail'
    · cases h
  · rename_i e x _
    dsimp only at h; split at h
    · simp only [Option.some.injEq] at h
      rcases hprod : binarizeChain k (triggerPremises e)
          (addNegatedConjuncts (.named x) (splitConjuncts e).2.1) with ⟨trig, k2⟩
      rw [hprod] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [axiomUsesPrefix, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_false_iff] at hax
      intro a ha
      rcases List.mem_cons.mp ha with rfl | htail
      · simp [axiomUsesClass, exprUsesClass_of_prefix hpref hax.2,
          exprUsesClass_of_prefix hpref hax.1]
      · have hrhsP : exprUsesPrefix binAbsorbPrefix
            (addNegatedConjuncts (.named x) (splitConjuncts e).2.1) = false :=
          exprUsesPrefix_addNegatedConjuncts hax.2 (splitConjuncts_neg_usesPrefix hax.1)
        have htail' : a ∈ (binarizeChain k (triggerPremises e)
            (addNegatedConjuncts (.named x) (splitConjuncts e).2.1)).1 := by
          rw [hprod]; exact htail
        have hge' : (binarizeChain k (triggerPremises e)
            (addNegatedConjuncts (.named x) (splitConjuncts e).2.1)).2 ≤ j := by
          rw [hprod]; exact hge
        exact binarizeChain_not_uses_ge k _ _ hge' (htr e hax.1)
          (exprUsesClass_of_prefix hpref hrhsP) a htail'
    · cases h
  · cases h

private theorem shouldBinaryAbsorb_len {pos neg : List ClassExpr}
    (h : shouldBinaryAbsorb pos neg = true) : 2 ≤ pos.length := by
  unfold shouldBinaryAbsorb at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem binaryAbsorbStep_sat_iff {D : DatatypeMap} {k k' : Nat} {ax : Axiom} {axs : List Axiom}
    {o : Ontology} (h : binaryAbsorbAxiom? k ax = some (axs, k'))
    (hax : axiomUsesPrefix binAbsorbPrefix ax = false)
    (ho : ∀ j, k ≤ j → ∀ a ∈ o, axiomUsesClass (binAbsorbName j) a = false) :
    Satisfiable D (axs ++ o) ↔ Satisfiable D (ax :: o) := by
  unfold binaryAbsorbAxiom? at h
  split at h
  · rename_i lhs rhs
    dsimp only at h; split at h
    · rename_i hcond
      have hlen : 2 ≤ (triggerPremises lhs).length :=
        Nat.le_trans (shouldBinaryAbsorb_len hcond) (triggerPremises_length_ge lhs)
      simp only [Option.some.injEq] at h
      have haxs : axs = (binarizeChain k (triggerPremises lhs)
          (addNegatedConjuncts rhs (splitConjuncts lhs).2.1)).1 :=
        (congrArg Prod.fst h).symm
      subst haxs
      simp only [axiomUsesPrefix, Bool.or_eq_false_iff] at hax
      rw [binarizeChain_sat_iff (D := D) k _ _ o hlen
        (fun j _ p hp => exprUsesClass_of_prefix (binAbsorbName_startsWith j)
          (triggerPremises_usesPrefix thing_startsWith_binAbsorbPrefix_false hax.1 p hp))
        (fun j _ => exprUsesClass_of_prefix (binAbsorbName_startsWith j)
          (exprUsesPrefix_addNegatedConjuncts hax.2 (splitConjuncts_neg_usesPrefix hax.1)))
        ho]
      constructor
      · rintro ⟨i, hch, hoi⟩
        refine ⟨i, satisfies_models fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact (subClass_split_iff i lhs rhs).mpr hch
        · exact hoi a ha'
      · rintro ⟨i, assign, hs⟩
        let j := i.withAnonymous assign
        exact ⟨j, (subClass_split_iff j lhs rhs).mp (hs _ (List.mem_cons_self ..)),
          fun a ha => hs a (List.mem_cons_of_mem _ ha)⟩
    · cases h
  · rename_i x e
    dsimp only at h; split at h
    · rename_i hcond
      have hlen : 2 ≤ (triggerPremises e).length :=
        Nat.le_trans (shouldBinaryAbsorb_len hcond) (triggerPremises_length_ge e)
      simp only [Option.some.injEq] at h
      rcases hprod : binarizeChain k (triggerPremises e)
          (addNegatedConjuncts (.named x) (splitConjuncts e).2.1) with ⟨trig, k2⟩
      rw [hprod] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp only [axiomUsesPrefix, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_false_iff] at hax
      have hreord : Satisfiable D ((.subClassOf (.named x) e :: trig) ++ o) ↔
          Satisfiable D (trig ++ (.subClassOf (.named x) e :: o)) :=
        satisfiable_congr_mem fun a => by
          simp only [List.cons_append, List.mem_cons, List.mem_append]
          constructor
          · rintro (rfl | h | h)
            · exact .inr (.inl rfl)
            · exact .inl h
            · exact .inr (.inr h)
          · rintro (h | rfl | h)
            · exact .inr (.inl h)
            · exact .inl rfl
            · exact .inr (.inr h)
      rw [hreord, show trig = (binarizeChain k (triggerPremises e)
          (addNegatedConjuncts (.named x) (splitConjuncts e).2.1)).1 by rw [hprod]]
      rw [binarizeChain_sat_iff (D := D) k _ _ (.subClassOf (.named x) e :: o) hlen
        (fun j _ p hp => exprUsesClass_of_prefix (binAbsorbName_startsWith j)
          (triggerPremises_usesPrefix thing_startsWith_binAbsorbPrefix_false hax.2 p hp))
        (fun j _ => exprUsesClass_of_prefix (binAbsorbName_startsWith j)
          (exprUsesPrefix_addNegatedConjuncts hax.1 (splitConjuncts_neg_usesPrefix hax.2)))
        (fun j hj a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · simp [axiomUsesClass,
              exprUsesClass_of_prefix (binAbsorbName_startsWith j) hax.1,
              exprUsesClass_of_prefix (binAbsorbName_startsWith j) hax.2]
          · exact ho j hj a ha')]
      constructor
      · rintro ⟨i, hch, hoi⟩
        refine ⟨i, satisfies_models fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact (equivalentPair_holds i (.named x) e).mpr
            ⟨hoi _ (List.mem_cons_self ..), (subClass_split_iff i e (.named x)).mpr hch⟩
        · exact hoi a (List.mem_cons_of_mem _ ha')
      · rintro ⟨i, assign, hs⟩
        let j := i.withAnonymous assign
        have heq := (equivalentPair_holds j (.named x) e).mp (hs _ (List.mem_cons_self ..))
        refine ⟨j, (subClass_split_iff j e (.named x)).mp heq.2, fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact heq.1
        · exact hs a (List.mem_cons_of_mem _ ha')
    · cases h
  · rename_i e x _
    dsimp only at h; split at h
    · rename_i hcond
      have hlen : 2 ≤ (triggerPremises e).length :=
        Nat.le_trans (shouldBinaryAbsorb_len hcond) (triggerPremises_length_ge e)
      simp only [Option.some.injEq] at h
      rcases hprod : binarizeChain k (triggerPremises e)
          (addNegatedConjuncts (.named x) (splitConjuncts e).2.1) with ⟨trig, k2⟩
      rw [hprod] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp only [axiomUsesPrefix, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_false_iff] at hax
      have hreord : Satisfiable D ((.subClassOf (.named x) e :: trig) ++ o) ↔
          Satisfiable D (trig ++ (.subClassOf (.named x) e :: o)) :=
        satisfiable_congr_mem fun a => by
          simp only [List.cons_append, List.mem_cons, List.mem_append]
          constructor
          · rintro (rfl | h | h)
            · exact .inr (.inl rfl)
            · exact .inl h
            · exact .inr (.inr h)
          · rintro (h | rfl | h)
            · exact .inr (.inl h)
            · exact .inl rfl
            · exact .inr (.inr h)
      rw [hreord, show trig = (binarizeChain k (triggerPremises e)
          (addNegatedConjuncts (.named x) (splitConjuncts e).2.1)).1 by rw [hprod]]
      rw [binarizeChain_sat_iff (D := D) k _ _ (.subClassOf (.named x) e :: o) hlen
        (fun j _ p hp => exprUsesClass_of_prefix (binAbsorbName_startsWith j)
          (triggerPremises_usesPrefix thing_startsWith_binAbsorbPrefix_false hax.1 p hp))
        (fun j _ => exprUsesClass_of_prefix (binAbsorbName_startsWith j)
          (exprUsesPrefix_addNegatedConjuncts hax.2 (splitConjuncts_neg_usesPrefix hax.1)))
        (fun j hj a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · simp [axiomUsesClass,
              exprUsesClass_of_prefix (binAbsorbName_startsWith j) hax.2,
              exprUsesClass_of_prefix (binAbsorbName_startsWith j) hax.1]
          · exact ho j hj a ha')]
      constructor
      · rintro ⟨i, hch, hoi⟩
        refine ⟨i, satisfies_models fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact (equivalentPair_holds i e (.named x)).mpr
            ⟨(subClass_split_iff i e (.named x)).mpr hch, hoi _ (List.mem_cons_self ..)⟩
        · exact hoi a (List.mem_cons_of_mem _ ha')
      · rintro ⟨i, assign, hs⟩
        let j := i.withAnonymous assign
        have heq := (equivalentPair_holds j e (.named x)).mp (hs _ (List.mem_cons_self ..))
        refine ⟨j, (subClass_split_iff j e (.named x)).mp heq.1, fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact heq.2
        · exact hs a (List.mem_cons_of_mem _ ha')
    · cases h
  · cases h

def binaryAbsorbList : Nat → List Axiom → List Axiom
  | _, [] => []
  | k, ax :: rest =>
    match binaryAbsorbAxiom? k ax with
    | some (axs, k') => axs ++ binaryAbsorbList k' rest
    | none => ax :: binaryAbsorbList k rest

theorem binaryAbsorbList_sat_iff {D : DatatypeMap} :
    ∀ (k : Nat) (L ctx : List Axiom),
      (∀ ax ∈ L, axiomUsesPrefix binAbsorbPrefix ax = false) →
      (∀ j, k ≤ j → ∀ ax ∈ ctx, axiomUsesClass (binAbsorbName j) ax = false) →
      (Satisfiable D (binaryAbsorbList k L ++ ctx) ↔ Satisfiable D (L ++ ctx))
  | _, [], _, _, _ => by simp [binaryAbsorbList]
  | k, ax :: rest, ctx, hL, hctx => by
    have hax := hL ax (List.mem_cons_self ..)
    have hrest : ∀ b ∈ rest, axiomUsesPrefix binAbsorbPrefix b = false :=
      fun b hb => hL b (List.mem_cons_of_mem _ hb)
    simp only [binaryAbsorbList, List.cons_append]
    cases h : binaryAbsorbAxiom? k ax with
    | none =>
      simp only [List.cons_append]
      have hreord : ∀ X : List Axiom,
          Satisfiable D (ax :: (X ++ ctx)) ↔ Satisfiable D (X ++ (ax :: ctx)) := fun X =>
        satisfiable_congr_mem fun a => by
          simp only [List.mem_cons, List.mem_append]
          constructor
          · rintro (rfl | h | h)
            · exact .inr (.inl rfl)
            · exact .inl h
            · exact .inr (.inr h)
          · rintro (h | rfl | h)
            · exact .inr (.inl h)
            · exact .inl rfl
            · exact .inr (.inr h)
      have hctx' : ∀ j, k ≤ j → ∀ b ∈ ax :: ctx, axiomUsesClass (binAbsorbName j) b = false := by
        intro j hj b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact axiomUsesClass_of_prefix (binAbsorbName_startsWith j) hax
        · exact hctx j hj b hb'
      exact (hreord _).trans ((binaryAbsorbList_sat_iff k rest (ax :: ctx) hrest hctx').trans (hreord _).symm)
    | some ak =>
      rcases ak with ⟨axs, k'⟩
      dsimp only
      have hge := binaryAbsorbAxiom_next_ge h
      have hreordL : Satisfiable D ((axs ++ binaryAbsorbList k' rest) ++ ctx) ↔
          Satisfiable D (binaryAbsorbList k' rest ++ (axs ++ ctx)) :=
        satisfiable_congr_mem fun a => by
          simp only [List.mem_append]
          constructor
          · rintro ((h | h) | h)
            · exact .inr (.inl h)
            · exact .inl h
            · exact .inr (.inr h)
          · rintro (h | h | h)
            · exact .inl (.inr h)
            · exact .inl (.inl h)
            · exact .inr h
      have hreordR : Satisfiable D (rest ++ (axs ++ ctx)) ↔
          Satisfiable D (axs ++ (rest ++ ctx)) :=
        satisfiable_congr_mem fun a => by
          simp only [List.mem_append]
          constructor
          · rintro (h | h | h)
            · exact .inr (.inl h)
            · exact .inl h
            · exact .inr (.inr h)
          · rintro (h | h | h)
            · exact .inr (.inl h)
            · exact .inl h
            · exact .inr (.inr h)
      have hctx' : ∀ j, k' ≤ j → ∀ b ∈ axs ++ ctx, axiomUsesClass (binAbsorbName j) b = false := by
        intro j hj b hb
        rcases List.mem_append.mp hb with hb' | hb'
        · exact binaryAbsorbAxiom_not_uses_ge h hj hax b hb'
        · exact hctx j (by omega) b hb'
      have hfresh : ∀ j, k ≤ j → ∀ b ∈ rest ++ ctx, axiomUsesClass (binAbsorbName j) b = false := by
        intro j hj b hb
        rcases List.mem_append.mp hb with hb' | hb'
        · exact axiomUsesClass_of_prefix (binAbsorbName_startsWith j) (hrest b hb')
        · exact hctx j hj b hb'
      exact hreordL.trans <|
        (binaryAbsorbList_sat_iff k' rest (axs ++ ctx) hrest hctx').trans <|
        hreordR.trans (binaryAbsorbStep_sat_iff h hax hfresh)

/-- P-ABS2 binary absorption pass. Skips the ontology unchanged if any axiom mentions
    `binAbsorbPrefix`. -/
def binaryAbsorb (o : Ontology) : Ontology :=
  if o.all (fun ax => !axiomUsesPrefix binAbsorbPrefix ax) then binaryAbsorbList 0 o else o

theorem binaryAbsorb_append_sat_iff {D : DatatypeMap} (o q : Ontology)
    (hq : ∀ ax ∈ q, axiomUsesPrefix binAbsorbPrefix ax = false) :
    Satisfiable D (binaryAbsorb o ++ q) ↔ Satisfiable D (o ++ q) := by
  unfold binaryAbsorb
  split
  · rename_i hall
    have hL : ∀ ax ∈ o, axiomUsesPrefix binAbsorbPrefix ax = false := fun ax hax => by
      have := List.all_eq_true.mp hall ax hax
      simpa using this
    exact binaryAbsorbList_sat_iff (D := D) 0 o q hL
      (fun j _ ax hax => axiomUsesClass_of_prefix (binAbsorbName_startsWith j) (hq ax hax))
  · exact Iff.rfl

theorem binaryAbsorb_sat_iff {D : DatatypeMap} (o : Ontology) :
    Satisfiable D (binaryAbsorb o) ↔ Satisfiable D o := by
  simpa using binaryAbsorb_append_sat_iff (D := D) o [] (by simp)

/-- Headline soundness theorem for P-ABS2 over the official `realDatatypeMap`. -/
theorem binaryAbsorb_sound (o : Ontology) :
    Satisfiable realDatatypeMap o ↔ Satisfiable realDatatypeMap (binaryAbsorb o) :=
  (binaryAbsorb_sat_iff (D := realDatatypeMap) o).symm

/-! ### Subsumption and unsatisfiability queries through binary absorption -/

section
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.Datatypes (datatypeMap)

private theorem entails_iff_not_sat_counter {O : Ontology} {qAx wAx : Axiom}
    (hneg : negateQueryAxiom qAx = some wAx) :
    Entails datatypeMap O [qAx] ↔ ¬ Satisfiable datatypeMap (wAx :: O) := by
  rw [counterexample_sat_iff O hneg]
  exact Classical.not_not.symm

theorem binaryAbsorb_entails_subClass_iff {o : Ontology} {a b : IRI}
    (ha : usesBinAbsorbPrefix a = false) (hb : usesBinAbsorbPrefix b = false) :
    Entails datatypeMap (binaryAbsorb o) [.subClassOf (.named a) (.named b)] ↔
      Entails datatypeMap o [.subClassOf (.named a) (.named b)] := by
  have hneg : negateQueryAxiom (.subClassOf (.named a) (.named b)) =
      some (existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))) := rfl
  rw [entails_iff_not_sat_counter hneg, entails_iff_not_sat_counter hneg]
  apply not_congr
  let wAx := existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))
  have hcons : ∀ O : Ontology, Satisfiable datatypeMap (wAx :: O) ↔ Satisfiable datatypeMap (O ++ [wAx]) :=
    fun O => satisfiable_congr_mem fun ax => by simp [or_comm]
  rw [hcons (binaryAbsorb o), hcons o]
  have hw : ∀ ax ∈ [wAx], axiomUsesPrefix binAbsorbPrefix ax = false := by
    intro ax hax
    rw [List.mem_singleton.mp hax]
    have hpa : a.startsWith binAbsorbPrefix = false := ha
    have hpb : b.startsWith binAbsorbPrefix = false := hb
    simp [wAx, existsWitnessAxiom, axiomUsesPrefix, exprUsesPrefix,
      thing_startsWith_binAbsorbPrefix_false, hpa, hpb]
  exact binaryAbsorb_append_sat_iff o [wAx] hw

private theorem entails_unsat_iff_not_sat_witness (O : Ontology) (a : IRI) :
    Entails datatypeMap O [.subClassOf (.named a) (.named nothing)] ↔
      ¬ Satisfiable datatypeMap (existsWitnessAxiom (.named a) :: O) := by
  have hneg : negateQueryAxiom (.subClassOf (.named a) (.named nothing)) =
      some (existsWitnessAxiom (.intersection (.named a) (.complement (.named nothing)))) := rfl
  rw [entails_iff_not_sat_counter hneg]
  apply not_congr
  constructor
  · rintro ⟨i, assign, hsat⟩
    refine ⟨i, assign, fun ax hax => ?_⟩
    rcases List.mem_cons.mp hax with rfl | htail
    · intro x hx
      obtain ⟨y, hxy, hy⟩ := hsat _ (List.mem_cons_self ..) x hx
      exact ⟨y, hxy, hy.1⟩
    · exact hsat ax (List.mem_cons_of_mem _ htail)
  · rintro ⟨i, assign, hsat⟩
    refine ⟨i, assign, fun ax hax => ?_⟩
    rcases List.mem_cons.mp hax with rfl | htail
    · intro x hx
      obtain ⟨y, hxy, hy⟩ := hsat _ (List.mem_cons_self ..) x hx
      exact ⟨y, hxy, hy, (i.withAnonymous assign).nothingExt y⟩
    · exact hsat ax (List.mem_cons_of_mem _ htail)

theorem binaryAbsorb_entails_unsat_iff {o : Ontology} {a : IRI}
    (ha : usesBinAbsorbPrefix a = false) :
    Entails datatypeMap (binaryAbsorb o) [.subClassOf (.named a) (.named nothing)] ↔
      Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] := by
  rw [entails_unsat_iff_not_sat_witness, entails_unsat_iff_not_sat_witness]
  apply not_congr
  let wAx := existsWitnessAxiom (.named a)
  have hcons : ∀ O : Ontology, Satisfiable datatypeMap (wAx :: O) ↔ Satisfiable datatypeMap (O ++ [wAx]) :=
    fun O => satisfiable_congr_mem fun ax => by simp [or_comm]
  rw [hcons (binaryAbsorb o), hcons o]
  have hw : ∀ ax ∈ [wAx], axiomUsesPrefix binAbsorbPrefix ax = false := by
    intro ax hax
    rw [List.mem_singleton.mp hax]
    have hpa : a.startsWith binAbsorbPrefix = false := ha
    simp [wAx, existsWitnessAxiom, axiomUsesPrefix, exprUsesPrefix,
      thing_startsWith_binAbsorbPrefix_false, hpa]
  exact binaryAbsorb_append_sat_iff o [wAx] hw

end

#print axioms binaryAbsorb_sound
#print axioms binaryAbsorb_sat_iff

end Sabrina.OWL2.BinaryAbsorption
