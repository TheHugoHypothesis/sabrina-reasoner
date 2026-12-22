import Sabrina.Calculi.Saturation.Horn.Canonical.Checker

/-! # Kernel-Verified Infinite Unravelled Canonical Model for Horn-$\mathcal{SHIQ}$

Constructs and verifies an **infinite tree-unravelled canonical model** directly
from a saturated `CBCert`, without copying nodes or materializing transitive
role closures:

1. **Infinite domain (`UnravelNode g`)**:
   Paths starting from any live context `h < g.numNodes`, following outgoing
   role-bundles `(rs, k)` of `g` while **reusing the parent** whenever an
   outgoing bundle shares a functional superrole with the converse of the
   incoming parent bundle (eliminating functional/inverse-functional conflicts
   without finite-model unravelling blowup).
2. **Propositional RBox closure (`RBoxClosure o (baseEdge g)`)**:
   All RBox axioms (`SubObjectPropertyOf`, `EquivalentObjectProperties`,
   `InverseObjectProperties`, `SymmetricObjectProperty`,
   `TransitiveObjectProperty`, `SubObjectPropertyChain`,
   `ReflexiveObjectProperty`) hold by construction in `Prop` with **zero
   runtime transitive-edge materialization**.
3. **Finite $O(|G| + |O|)$ kernel-verified checker (`checkUnravelModel`)**:
   - Verifies a sound and complete 1-step role hierarchy `RBoxInfo` against `o`.
   - Verifies `FunctionalObjectProperty` and `InverseFunctionalObjectProperty`
     on the entire infinite tree via an $O(|G|)$ local bundle degree check.
   - Verifies all Horn-$\mathcal{SHIQ}$ TBox axioms via sound `mustHold` /
     `mayHold` abstract evaluation with backward reachability verification for
     transitive roles.

Zero `sorry`, zero `admit`, strictly `[propext, Classical.choice, Quot.sound]`. -/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

local instance : Inhabited ObjectProperty := ⟨.named ""⟩

local instance : Hashable ObjectProperty where
  hash
    | .named p => mixHash 1 (hash p)
    | .inverse p => mixHash 2 (hash p)

/-! ### 1. Propositional RBox Closure (`RBoxClosure`) -/

/-- Exact propositional RBox closure of a base object-property relation `base` under `o`.
    Every RBox axiom of `o` holds by construction without materializing edges at runtime. -/
inductive RBoxClosure (o : Ontology) {α : Type} (base : ObjectProperty → α → α → Prop) :
    ObjectProperty → α → α → Prop where
  | base {r x y} : base r x y → RBoxClosure o base r x y
  | conv {r x y} : RBoxClosure o base r x y → RBoxClosure o base r.converse y x
  | top {x y} : RBoxClosure o base (.named topObjectProperty) x y
  | sub {r s x y} : Axiom.subObjectProperty r s ∈ o →
      RBoxClosure o base r x y → RBoxClosure o base s x y
  | equiv {rs r0 r x y} : Axiom.equivalentObjectProperties rs ∈ o →
      r0 ∈ rs → r ∈ rs → RBoxClosure o base r0 x y → RBoxClosure o base r x y
  | inv_lr {r s x y} : Axiom.inverseObjectProperties r s ∈ o →
      RBoxClosure o base r x y → RBoxClosure o base s y x
  | inv_rl {r s x y} : Axiom.inverseObjectProperties r s ∈ o →
      RBoxClosure o base s x y → RBoxClosure o base r y x
  | symm {r x y} : Axiom.symmetricObjectProperty r ∈ o →
      RBoxClosure o base r x y → RBoxClosure o base r y x
  | trans {r x y z} : Axiom.transitiveObjectProperty r ∈ o →
      RBoxClosure o base r x y → RBoxClosure o base r y z → RBoxClosure o base r x z
  | chain1 {r s x y} : Axiom.subObjectPropertyChain [r] s ∈ o →
      RBoxClosure o base r x y → RBoxClosure o base s x y
  | chain0 {s x} : Axiom.subObjectPropertyChain [] s ∈ o →
      RBoxClosure o base s x x
  | refl {r x} : Axiom.reflexiveObjectProperty r ∈ o →
      RBoxClosure o base r x x

private theorem objectProperty_converse_converse (r : ObjectProperty) :
    r.converse.converse = r := by
  cases r <;> rfl

private theorem rboxClosure_converse_iff {o : Ontology} {α : Type}
    {base : ObjectProperty → α → α → Prop} {r : ObjectProperty} {x y : α} :
    RBoxClosure o base r.converse y x ↔ RBoxClosure o base r x y := by
  constructor
  · intro h; simpa [objectProperty_converse_converse] using RBoxClosure.conv h
  · exact RBoxClosure.conv

private theorem rboxClosure_map {o : Ontology} {α β : Type}
    {b1 : ObjectProperty → α → α → Prop} {b2 : ObjectProperty → β → β → Prop}
    (f : α → β) (hf : ∀ r x y, b1 r x y → b2 r (f x) (f y)) :
    ∀ {r x y}, RBoxClosure o b1 r x y → RBoxClosure o b2 r (f x) (f y)
  | _, _, _, .base h => .base (hf _ _ _ h)
  | _, _, _, .conv h => .conv (rboxClosure_map f hf h)
  | _, _, _, .top => .top
  | _, _, _, .sub hax h => .sub hax (rboxClosure_map f hf h)
  | _, _, _, .equiv hax h1 h2 h => .equiv hax h1 h2 (rboxClosure_map f hf h)
  | _, _, _, .inv_lr hax h => .inv_lr hax (rboxClosure_map f hf h)
  | _, _, _, .inv_rl hax h => .inv_rl hax (rboxClosure_map f hf h)
  | _, _, _, .symm hax h => .symm hax (rboxClosure_map f hf h)
  | _, _, _, .trans hax h1 h2 => .trans hax (rboxClosure_map f hf h1) (rboxClosure_map f hf h2)
  | _, _, _, .chain1 hax h => .chain1 hax (rboxClosure_map f hf h)
  | _, _, _, .chain0 hax => .chain0 hax
  | _, _, _, .refl hax => .refl hax

/-! ### 2. Verified 1-Step Role Hierarchy (`RBoxInfo`) -/

/-- Justification for a single-step role inclusion `r ⊑*_1 s` entailed by `o`. -/
inductive RStepJust where
  | refl
  | sub (axIdx : Nat) (conv : Bool)
  | equiv (axIdx : Nat) (conv : Bool)
  | inv (axIdx : Nat) (swap : Bool) (conv : Bool)
  | symm (axIdx : Nat) (conv : Bool)
  | chain1 (axIdx : Nat) (conv : Bool)
  | trans (i1 i2 : Nat)
  deriving DecidableEq, Repr, Inhabited

structure RStepFact where
  r : ObjectProperty
  s : ObjectProperty
  just : RStepJust
  deriving DecidableEq, Repr, Inhabited

/-- Precomputed 1-step role hierarchy & transitivity/simplicity tables for `o`. -/
structure RBoxInfo where
  steps : Array RStepFact
  sups : Std.HashMap ObjectProperty (Array ObjectProperty)
  subs : Std.HashMap ObjectProperty (Array ObjectProperty)
  transRoles : Std.HashSet ObjectProperty
  reflRoles : Std.HashSet ObjectProperty
  deriving Inhabited

def RBoxInfo.hasSup (rb : RBoxInfo) (r s : ObjectProperty) : Bool :=
  r == s || (rb.sups.getD r #[]).contains s

def checkRStepFact (axArr : Array Axiom) (steps : Array RStepFact) (idx : Nat) : Bool :=
  match steps[idx]? with
  | none => false
  | some rf =>
    match rf.just with
    | .refl => rf.r == rf.s
    | .sub axIdx conv =>
      match axArr[axIdx]? with
      | some (.subObjectProperty a b) =>
        if conv then a.converse == rf.r && b.converse == rf.s
        else a == rf.r && b == rf.s
      | _ => false
    | .equiv axIdx conv =>
      match axArr[axIdx]? with
      | some (.equivalentObjectProperties rs) =>
        if conv then rs.contains rf.r.converse && rs.contains rf.s.converse
        else rs.contains rf.r && rs.contains rf.s
      | _ => false
    | .inv axIdx swap conv =>
      match axArr[axIdx]? with
      | some (.inverseObjectProperties a b) =>
        let (x, y) := if swap then (b, a.converse) else (a, b.converse)
        if conv then x.converse == rf.r && y.converse == rf.s
        else x == rf.r && y == rf.s
      | _ => false
    | .symm axIdx conv =>
      match axArr[axIdx]? with
      | some (.symmetricObjectProperty a) =>
        if conv then a.converse == rf.r && a == rf.s
        else a == rf.r && a.converse == rf.s
      | _ => false
    | .chain1 axIdx conv =>
      match axArr[axIdx]? with
      | some (.subObjectPropertyChain [a] b) =>
        if conv then a.converse == rf.r && b.converse == rf.s
        else a == rf.r && b == rf.s
      | _ => false
    | .trans i1 i2 =>
      i1 < idx && i2 < idx &&
      match steps[i1]?, steps[i2]? with
      | some f1, some f2 => f1.r == rf.r && f1.s == f2.r && f2.s == rf.s
      | _, _ => false

/-- Check `RBoxInfo` is:
    1. Sound (`steps` verified, every `s ∈ sups[r]` appears in `steps`),
    2. Complete for 1-step RBox axioms of `o` (transitive, converse-closed, covers `o`),
    3. Consistent with `subs` (`hasSup r s → r ∈ subs[s]` whenever `r ≠ s`),
    4. Sound/complete for `transRoles` (every `TransitiveObjectProperty t` in `o` has `t, t⁻ ∈ transRoles`),
    5. Free of non-unary chains (`|rs| ≥ 2`) and `bottomObjectProperty` RBox conclusions. -/
def checkRBoxInfo (o : Ontology) (rb : RBoxInfo) : Bool :=
  let axArr := o.toArray
  let stepsOk := allRangeSeq (checkRStepFact axArr rb.steps) 0 rb.steps.size
  let stepSet : Std.HashSet (ObjectProperty × ObjectProperty) :=
    rb.steps.foldl (fun acc f => acc.insert (f.r, f.s)) {}
  let supsSound := rb.sups.toList.all fun (r, ss) =>
    ss.all fun s => r == s || stepSet.contains (r, s)
  let supsTrans := rb.sups.toList.all fun (r, ss) =>
    ss.all fun s =>
      rb.hasSup r.converse s.converse &&
      (rb.sups.getD s #[]).all (fun t => rb.hasSup r t) &&
      (r == s || (rb.subs.getD s #[]).contains r)
  let axsOk := axArr.all fun ax =>
    match ax with
    | .subObjectProperty r s =>
      Profile.objPropIRI s != bottomObjectProperty &&
      rb.hasSup r s && rb.hasSup r.converse s.converse
    | .equivalentObjectProperties rs =>
      rs.all fun r =>
        Profile.objPropIRI r != bottomObjectProperty &&
        rs.all fun s => rb.hasSup r s && rb.hasSup r.converse s.converse
    | .inverseObjectProperties r s =>
      Profile.objPropIRI r != bottomObjectProperty &&
      Profile.objPropIRI s != bottomObjectProperty &&
      rb.hasSup r s.converse && rb.hasSup r.converse s &&
      rb.hasSup s r.converse && rb.hasSup s.converse r
    | .symmetricObjectProperty r =>
      Profile.objPropIRI r != bottomObjectProperty &&
      rb.hasSup r r.converse && rb.hasSup r.converse r
    | .transitiveObjectProperty r =>
      Profile.objPropIRI r != bottomObjectProperty &&
      rb.transRoles.contains r && rb.transRoles.contains r.converse
    | .subObjectPropertyChain rs s =>
      Profile.objPropIRI s != bottomObjectProperty &&
      match rs with
      | [] => rb.reflRoles.contains s && rb.reflRoles.contains s.converse
      | [r] => rb.hasSup r s && rb.hasSup r.converse s.converse
      | _ => false
    | .reflexiveObjectProperty r =>
      Profile.objPropIRI r != bottomObjectProperty &&
      rb.reflRoles.contains r && rb.reflRoles.contains r.converse
    | _ => true
  stepsOk && supsSound && supsTrans && axsOk

private theorem array_all_iff_u {α : Type} {xs : Array α} {p : α → Bool} :
    xs.all p = true ↔ ∀ x ∈ xs.toList, p x = true := by
  rw [← Array.all_toList, List.all_eq_true]

private theorem array_any_iff_u {α : Type} {xs : Array α} {p : α → Bool} :
    xs.any p = true ↔ ∃ x ∈ xs.toList, p x = true := by
  rw [← Array.any_toList, List.any_eq_true]

private theorem array_contains_iff_u {α : Type} [BEq α] [LawfulBEq α] {xs : Array α} {a : α} :
    xs.contains a = true ↔ a ∈ xs.toList := by
  rw [Array.contains_iff_mem, Array.mem_def]

private theorem mem_of_getElem?_u {α : Type} {xs : Array α} {idx : Nat} {v : α}
    (h : xs[idx]? = some v) : v ∈ xs.toList := by
  have hlt : idx < xs.size := by
    apply Classical.byContradiction; intro hge
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  rw [Array.getElem?_eq_getElem hlt] at h
  cases h
  exact Array.getElem_mem_toList hlt

private theorem checkRStepFact_sound {o : Ontology} {α : Type}
    {base : ObjectProperty → α → α → Prop} {steps : Array RStepFact}
    (hall : ∀ idx, idx < steps.size → checkRStepFact o.toArray steps idx = true) :
    ∀ (idx : Nat) (rf : RStepFact), steps[idx]? = some rf →
      ∀ x y, RBoxClosure o base rf.r x y → RBoxClosure o base rf.s x y := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro rf hrf
    have hlt : idx < steps.size := by
      apply Classical.byContradiction; intro hge
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrf; cases hrf
    have hchk := hall idx hlt
    unfold checkRStepFact at hchk
    rw [hrf] at hchk
    cases hj : rf.just with
    | refl =>
      simp only [hj, beq_iff_eq] at hchk
      intro x y hxy; rwa [← hchk]
    | sub axIdx conv =>
      simp only [hj] at hchk
      cases hax : o.toArray[axIdx]? with
      | none => rw [hax] at hchk; cases hchk
      | some ax =>
        rw [hax] at hchk
        cases ax with
        | subObjectProperty a b =>
          have hmem : Axiom.subObjectProperty a b ∈ o := by
            have := mem_of_getElem?_u hax; simpa using this
          cases conv
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
            obtain ⟨hr, hs⟩ := hchk
            intro x y hxy; rw [← hs]; exact .sub hmem (hr ▸ hxy)
          · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
            obtain ⟨hr, hs⟩ := hchk
            intro x y hxy
            rw [← hs]; apply RBoxClosure.conv
            exact .sub hmem (rboxClosure_converse_iff.mp (hr ▸ hxy))
        | _ => cases hchk
    | equiv axIdx conv =>
      simp only [hj] at hchk
      cases hax : o.toArray[axIdx]? with
      | none => rw [hax] at hchk; cases hchk
      | some ax =>
        rw [hax] at hchk
        cases ax with
        | equivalentObjectProperties rs =>
          have hmem : Axiom.equivalentObjectProperties rs ∈ o := by
            have := mem_of_getElem?_u hax; simpa using this
          cases conv
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.contains_iff_mem] at hchk
            intro x y hxy; exact .equiv hmem hchk.1 hchk.2 hxy
          · simp only [↓reduceIte, Bool.and_eq_true, List.contains_iff_mem] at hchk
            intro x y hxy
            rw [← objectProperty_converse_converse rf.s]
            exact .conv (.equiv hmem hchk.1 hchk.2 (.conv hxy))
        | _ => cases hchk
    | inv axIdx swap conv =>
      simp only [hj] at hchk
      cases hax : o.toArray[axIdx]? with
      | none => rw [hax] at hchk; cases hchk
      | some ax =>
        rw [hax] at hchk
        cases ax with
        | inverseObjectProperties a b =>
          have hmem : Axiom.inverseObjectProperties a b ∈ o := by
            have := mem_of_getElem?_u hax; simpa using this
          cases swap <;> cases conv <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
          · obtain ⟨hr, hs⟩ := hchk
            intro x y hxy; rw [← hs]; exact .conv (.inv_lr hmem (hr ▸ hxy))
          · obtain ⟨hr, hs⟩ := hchk
            intro x y hxy
            rw [← hs, objectProperty_converse_converse]
            exact .inv_lr hmem (rboxClosure_converse_iff.mp (hr ▸ hxy))
          · obtain ⟨hr, hs⟩ := hchk
            intro x y hxy; rw [← hs]; exact .conv (.inv_rl hmem (hr ▸ hxy))
          · obtain ⟨hr, hs⟩ := hchk
            intro x y hxy
            rw [← hs, objectProperty_converse_converse]
            exact .inv_rl hmem (rboxClosure_converse_iff.mp (hr ▸ hxy))
        | _ => cases hchk
    | symm axIdx conv =>
      simp only [hj] at hchk
      cases hax : o.toArray[axIdx]? with
      | none => rw [hax] at hchk; cases hchk
      | some ax =>
        rw [hax] at hchk
        cases ax with
        | symmetricObjectProperty a =>
          have hmem : Axiom.symmetricObjectProperty a ∈ o := by
            have := mem_of_getElem?_u hax; simpa using this
          cases conv <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
          · obtain ⟨hr, hs⟩ := hchk
            intro x y hxy; rw [← hs]; exact .conv (.symm hmem (hr ▸ hxy))
          · obtain ⟨hr, hs⟩ := hchk
            intro x y hxy
            rw [← hs]; exact .symm hmem (rboxClosure_converse_iff.mp (hr ▸ hxy))
        | _ => cases hchk
    | chain1 axIdx conv =>
      simp only [hj] at hchk
      cases hax : o.toArray[axIdx]? with
      | none => rw [hax] at hchk; cases hchk
      | some ax =>
        rw [hax] at hchk
        cases ax with
        | subObjectPropertyChain rs b =>
          cases rs with
          | nil => cases hchk
          | cons a tl =>
            cases tl with
            | cons _ _ => cases hchk
            | nil =>
              have hmem : Axiom.subObjectPropertyChain [a] b ∈ o := by
                have := mem_of_getElem?_u hax; simpa using this
              cases conv <;>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
              · obtain ⟨hr, hs⟩ := hchk
                intro x y hxy; rw [← hs]; exact .chain1 hmem (hr ▸ hxy)
              · obtain ⟨hr, hs⟩ := hchk
                intro x y hxy
                rw [← hs]; exact .conv (.chain1 hmem (rboxClosure_converse_iff.mp (hr ▸ hxy)))
        | _ => cases hchk
    | trans i1 i2 =>
      simp only [hj, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hi1, hi2⟩, hrest⟩ := hchk
      cases h1 : steps[i1]? with
      | none => rw [h1] at hrest; cases hrest
      | some f1 =>
        cases h2 : steps[i2]? with
        | none => rw [h1, h2] at hrest; cases hrest
        | some f2 =>
          rw [h1, h2] at hrest
          simp only [Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨⟨he1, he2⟩, he3⟩ := hrest
          intro x y hxy
          rw [← he3]
          exact ih i2 hi2 f2 h2 x y (he2 ▸ ih i1 hi1 f1 h1 x y (he1.symm ▸ hxy))

private theorem mem_stepSet_of_foldl {steps : List RStepFact}
    {s0 : Std.HashSet (ObjectProperty × ObjectProperty)} {p : ObjectProperty × ObjectProperty}
    (h : p ∈ steps.foldl (fun acc f => acc.insert (f.r, f.s)) s0) :
    p ∈ s0 ∨ ∃ f ∈ steps, (f.r, f.s) = p := by
  induction steps generalizing s0 with
  | nil => exact .inl h
  | cons f rest ih =>
    rcases ih h with h' | ⟨f', hf', heq⟩
    · rcases Std.HashSet.mem_insert.mp h' with heq | hmem
      · exact .inr ⟨f, List.mem_cons_self .., (beq_iff_eq.mp heq)⟩
      · exact .inl hmem
    · exact .inr ⟨f', List.mem_cons_of_mem _ hf', heq⟩

private theorem getD_mem_toList_of_contains {κ ν : Type} [BEq κ] [LawfulBEq κ] [Hashable κ]
    {m : Std.HashMap κ (Array ν)} {k : κ} {v : ν} [BEq ν] [LawfulBEq ν]
    (h : (m.getD k #[]).contains v = true) :
    ∃ vs, (k, vs) ∈ m.toList ∧ v ∈ vs.toList := by
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  cases hk : m[k]? with
  | none => rw [hk] at h; simp at h
  | some vs =>
    rw [hk] at h
    exact ⟨vs, Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hk, array_contains_iff_u.mp h⟩

theorem RBoxInfo.hasSup_sound {o : Ontology} {α : Type}
    {base : ObjectProperty → α → α → Prop} {rb : RBoxInfo}
    (hchk : checkRBoxInfo o rb = true) {r s : ObjectProperty}
    (hs : rb.hasSup r s = true) :
    ∀ x y, RBoxClosure o base r x y → RBoxClosure o base s x y := by
  unfold RBoxInfo.hasSup at hs
  rcases Bool.or_eq_true _ _ |>.mp hs with heq | hmem
  · have := beq_iff_eq.mp heq; subst this; intro x y h; exact h
  · unfold checkRBoxInfo at hchk
    simp only [Bool.and_eq_true, allRangeSeq_iff, List.all_eq_true] at hchk
    obtain ⟨⟨⟨hsteps, hsound⟩, _⟩, _⟩ := hchk
    obtain ⟨vs, hkv, hv⟩ := getD_mem_toList_of_contains hmem
    have hsOk := array_all_iff_u.mp (hsound (r, vs) hkv) s hv
    rcases Bool.or_eq_true _ _ |>.mp hsOk with heq | hstep
    · have := beq_iff_eq.mp heq; subst this; intro x y h; exact h
    · have hmemSet : (r, s) ∈ rb.steps.foldl (fun (acc : Std.HashSet (ObjectProperty × ObjectProperty)) f => acc.insert (f.r, f.s)) {} :=
        Std.HashSet.contains_iff_mem.mp (by simpa using hstep)
      rw [← Array.foldl_toList] at hmemSet
      rcases mem_stepSet_of_foldl hmemSet with hbot | ⟨f, hf, heq⟩
      · simp at hbot
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hf
        have hidx' : idx < rb.steps.size := by simpa using hidx
        have hget : rb.steps[idx]? = some rb.steps[idx] := Array.getElem?_eq_getElem hidx'
        have hr : rb.steps[idx].r = r := congrArg Prod.fst heq
        have hs' : rb.steps[idx].s = s := congrArg Prod.snd heq
        intro x y hxy
        rw [← hs']
        exact checkRStepFact_sound (fun i hi => hsteps i (Nat.zero_le _) hi) idx rb.steps[idx] hget x y (hr.symm ▸ hxy)

theorem RBoxInfo.hasSup_refl (rb : RBoxInfo) (r : ObjectProperty) :
    rb.hasSup r r = true := by
  simp [RBoxInfo.hasSup]

theorem RBoxInfo.hasSup_conv {o : Ontology} {rb : RBoxInfo}
    (hchk : checkRBoxInfo o rb = true) {r s : ObjectProperty}
    (h : rb.hasSup r s = true) : rb.hasSup r.converse s.converse = true := by
  unfold RBoxInfo.hasSup at h
  rcases Bool.or_eq_true _ _ |>.mp h with heq | hmem
  · have := beq_iff_eq.mp heq; subst this; exact rb.hasSup_refl _
  · unfold checkRBoxInfo at hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    obtain ⟨⟨_, htrans⟩, _⟩ := hchk
    obtain ⟨vs, hkv, hv⟩ := getD_mem_toList_of_contains hmem
    have h1 := array_all_iff_u.mp (htrans (r, vs) hkv) s hv
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1

theorem RBoxInfo.hasSup_trans {o : Ontology} {rb : RBoxInfo}
    (hchk : checkRBoxInfo o rb = true) {r s t : ObjectProperty}
    (h1 : rb.hasSup r s = true) (h2 : rb.hasSup s t = true) : rb.hasSup r t = true := by
  unfold RBoxInfo.hasSup at h1 h2
  rcases Bool.or_eq_true _ _ |>.mp h1 with heq | hm1
  · have := beq_iff_eq.mp heq; subst this
    simpa [RBoxInfo.hasSup] using h2
  · rcases Bool.or_eq_true _ _ |>.mp h2 with heq | hm2
    · have := beq_iff_eq.mp heq; subst this
      simpa [RBoxInfo.hasSup] using Or.inr hm1
    · unfold checkRBoxInfo at hchk
      simp only [Bool.and_eq_true, List.all_eq_true] at hchk
      obtain ⟨⟨_, htrans⟩, _⟩ := hchk
      obtain ⟨vs, hkv, hv⟩ := getD_mem_toList_of_contains hm1
      have hrow := array_all_iff_u.mp (htrans (r, vs) hkv) s hv
      simp only [Bool.and_eq_true] at hrow
      exact array_all_iff_u.mp hrow.1.2 t (array_contains_iff_u.mp hm2)

theorem RBoxInfo.subs_complete {o : Ontology} {rb : RBoxInfo}
    (hchk : checkRBoxInfo o rb = true) {r s : ObjectProperty}
    (h : rb.hasSup r s = true) : r = s ∨ r ∈ (rb.subs.getD s #[]).toList := by
  unfold RBoxInfo.hasSup at h
  rcases Bool.or_eq_true _ _ |>.mp h with heq | hm
  · exact .inl (beq_iff_eq.mp heq)
  · unfold checkRBoxInfo at hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    obtain ⟨⟨_, htrans⟩, _⟩ := hchk
    obtain ⟨vs, hkv, hv⟩ := getD_mem_toList_of_contains hm
    have hrow := array_all_iff_u.mp (htrans (r, vs) hkv) s hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrow
    rcases hrow.2 with rfl | hsub
    · exact .inl rfl
    · exact .inr (array_contains_iff_u.mp hsub)

/-- Simple role predicate in `o`: no transitive, reflexive, or 0-ary chain subrole,
    and neither `topObjectProperty` nor `bottomObjectProperty` (nor `top` as a subrole).
    Runs in $O(|\text{subs}(f)|)$ without scanning `o`. -/
def isSimpleRole (rb : RBoxInfo) (f : ObjectProperty) : Bool :=
  Profile.objPropIRI f != topObjectProperty &&
  Profile.objPropIRI f != bottomObjectProperty &&
  !rb.hasSup (.named topObjectProperty) f &&
  !rb.hasSup (.inverse topObjectProperty) f &&
  ((rb.subs.getD f #[]).push f).all fun r0 =>
    !rb.transRoles.contains r0 && !rb.reflRoles.contains r0

/-- On a simple role `f`, every `RBoxClosure` edge comes from a single `base` edge
    (or its converse) along a 1-step subrole of `f`. -/
theorem rboxClosure_simple {o : Ontology} {α : Type}
    {base : ObjectProperty → α → α → Prop} {rb : RBoxInfo}
    (hchk : checkRBoxInfo o rb = true) {f : ObjectProperty}
    (hsimp : isSimpleRole rb f = true) :
    ∀ {s x y}, RBoxClosure o base s x y →
      (rb.hasSup s f = true →
        ∃ r, rb.hasSup r f = true ∧ (base r x y ∨ base r.converse y x)) ∧
      (rb.hasSup s.converse f = true →
        ∃ r, rb.hasSup r f = true ∧ (base r y x ∨ base r.converse x y)) := by
  have haxAll : ∀ ax ∈ o,
      (match ax with
       | .subObjectProperty r s =>
         Profile.objPropIRI s != bottomObjectProperty && rb.hasSup r s && rb.hasSup r.converse s.converse
       | .equivalentObjectProperties rs =>
         rs.all fun r => Profile.objPropIRI r != bottomObjectProperty &&
           rs.all fun s => rb.hasSup r s && rb.hasSup r.converse s.converse
       | .inverseObjectProperties r s =>
         Profile.objPropIRI r != bottomObjectProperty && Profile.objPropIRI s != bottomObjectProperty &&
         rb.hasSup r s.converse && rb.hasSup r.converse s &&
         rb.hasSup s r.converse && rb.hasSup s.converse r
       | .symmetricObjectProperty r =>
         Profile.objPropIRI r != bottomObjectProperty && rb.hasSup r r.converse && rb.hasSup r.converse r
       | .transitiveObjectProperty r =>
         Profile.objPropIRI r != bottomObjectProperty && rb.transRoles.contains r && rb.transRoles.contains r.converse
       | .subObjectPropertyChain rs s =>
         Profile.objPropIRI s != bottomObjectProperty &&
         match rs with
         | [] => rb.reflRoles.contains s && rb.reflRoles.contains s.converse
         | [r] => rb.hasSup r s && rb.hasSup r.converse s.converse
         | _ => false
       | .reflexiveObjectProperty r =>
         Profile.objPropIRI r != bottomObjectProperty && rb.reflRoles.contains r && rb.reflRoles.contains r.converse
       | _ => true) = true := by
    unfold checkRBoxInfo at hchk
    simp only [Bool.and_eq_true] at hchk
    have := array_all_iff_u.mp hchk.2
    intro ax hax; exact this ax (by simpa using hax)
  unfold isSimpleRole at hsimp
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hsimp
  obtain ⟨⟨⟨⟨_, _⟩, htop1⟩, htop2⟩, hnoTR⟩ := hsimp
  have htopNoSup : rb.hasSup (.named topObjectProperty) f = false ∧
      rb.hasSup (.inverse topObjectProperty) f = false := ⟨htop1, htop2⟩
  have hsubMem : ∀ r0, rb.hasSup r0 f = true → r0 ∈ ((rb.subs.getD f #[]).push f).toList := by
    intro r0 hr0
    rcases rb.subs_complete hchk hr0 with rfl | hsub
    · simp
    · simp [hsub]
  have hnoTrans : ∀ r0, rb.hasSup r0 f = true → rb.transRoles.contains r0 = false := by
    intro r0 hr0
    have h1 := array_all_iff_u.mp hnoTR r0 (hsubMem r0 hr0)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact h1.1
  have hnoRefl : ∀ r0, rb.hasSup r0 f = true → rb.reflRoles.contains r0 = false := by
    intro r0 hr0
    have h1 := array_all_iff_u.mp hnoTR r0 (hsubMem r0 hr0)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact h1.2
  intro s x y hrel
  induction hrel with
  | base hb =>
    rename_i r x y
    exact ⟨fun hs => ⟨r, hs, .inl hb⟩,
           fun hs => ⟨r.converse, hs, .inr (by simpa [objectProperty_converse_converse] using hb)⟩⟩
  | conv _ ih =>
    simpa [objectProperty_converse_converse] using And.intro ih.2 ih.1
  | top =>
    exact ⟨fun hs => (by rw [htopNoSup.1] at hs; cases hs),
           fun hs => (by change rb.hasSup (.inverse topObjectProperty) f = true at hs; rw [htopNoSup.2] at hs; cases hs)⟩
  | sub hax _ ih =>
    have h1 := haxAll _ hax
    simp only [Bool.and_eq_true] at h1
    exact ⟨fun hs => ih.1 (rb.hasSup_trans hchk h1.1.2 hs),
           fun hs => ih.2 (rb.hasSup_trans hchk h1.2 hs)⟩
  | equiv hax h1 h2 _ ih =>
    have he := haxAll _ hax
    have he1 := List.all_eq_true.mp he _ h1
    simp only [Bool.and_eq_true] at he1
    have he2 := List.all_eq_true.mp he1.2 _ h2
    simp only [Bool.and_eq_true] at he2
    exact ⟨fun hs => ih.1 (rb.hasSup_trans hchk he2.1 hs),
           fun hs => ih.2 (rb.hasSup_trans hchk he2.2 hs)⟩
  | inv_lr hax _ ih =>
    have hi := haxAll _ hax
    simp only [Bool.and_eq_true] at hi
    exact ⟨fun hs => ih.2 (rb.hasSup_trans hchk hi.1.1.2 hs),
           fun hs => ih.1 (rb.hasSup_trans hchk hi.1.1.1.2 hs)⟩
  | inv_rl hax _ ih =>
    have hi := haxAll _ hax
    simp only [Bool.and_eq_true] at hi
    exact ⟨fun hs => ih.2 (rb.hasSup_trans hchk hi.2 hs),
           fun hs => ih.1 (rb.hasSup_trans hchk hi.1.2 hs)⟩
  | symm hax _ ih =>
    have hsy := haxAll _ hax
    simp only [Bool.and_eq_true] at hsy
    exact ⟨fun hs => ih.2 (rb.hasSup_trans hchk hsy.2 hs),
           fun hs => ih.1 (rb.hasSup_trans hchk hsy.1.2 hs)⟩
  | @trans t _ _ _ hax _ _ _ _ =>
    have ht := haxAll _ hax
    simp only [Bool.and_eq_true] at ht
    exact ⟨fun hs => (by have := hnoTrans t hs; rw [ht.1.2] at this; cases this),
           fun hs => (by have := hnoTrans t.converse hs; rw [ht.2] at this; cases this)⟩
  | chain1 hax _ ih =>
    have hc := haxAll _ hax
    simp only [Bool.and_eq_true] at hc
    exact ⟨fun hs => ih.1 (rb.hasSup_trans hchk hc.2.1 hs),
           fun hs => ih.2 (rb.hasSup_trans hchk hc.2.2 hs)⟩
  | @chain0 s0 _ hax =>
    have hc := haxAll _ hax
    simp only [Bool.and_eq_true] at hc
    exact ⟨fun hs => (by have := hnoRefl s0 hs; rw [hc.2.1] at this; cases this),
           fun hs => (by have := hnoRefl s0.converse hs; rw [hc.2.2] at this; cases this)⟩
  | @refl r0 _ hax =>
    have hr := haxAll _ hax
    simp only [Bool.and_eq_true] at hr
    exact ⟨fun hs => (by have := hnoRefl r0 hs; rw [hr.1.2] at this; cases this),
           fun hs => (by have := hnoRefl r0.converse hs; rw [hr.2] at this; cases this)⟩

/-! ### 3. UnravelGraph & Infinite Tree Domain (`UnravelNode`) -/

/-- Finite context graph whose infinite tree unravelling is a Horn-$\mathcal{SHIQ}$ model. -/
structure UnravelGraph where
  numNodes : Nat
  nodeClasses : Array (Std.HashSet IRI)
  clsNodes : Std.HashMap IRI (Array Nat)
  bundles : Array (Array (Array ObjectProperty × Nat))
  selfLoops : Array (Array ObjectProperty)
  funcRoles : Array ObjectProperty
  funcRoleSet : Std.HashSet ObjectProperty
  rb : RBoxInfo
  /-- Precomputed projected 1-step symmetric adjacency: `k ∈ projOut[h][r]` and `h ∈ projIn[k][r]`. -/
  projOut : Array (Std.HashMap ObjectProperty (Array Nat))
  projIn : Array (Std.HashMap ObjectProperty (Array Nat))
  /-- Precomputed incoming bundles per node `h` whose converse hits some `f ∈ funcRoleSet`. -/
  inBundles : Array (Array (Nat × Array ObjectProperty))
  deriving Inhabited

def UnravelGraph.hasCls (g : UnravelGraph) (c : IRI) (x : Nat) : Bool :=
  if c == thing then true
  else if c == nothing then false
  else (g.nodeClasses.getD x {}).contains c

/-- Whether a bundle `rs` has any role with a functional superrole in `g.funcRoleSet`. -/
def bundleHitsAnyFunc (g : UnravelGraph) (rs : Array ObjectProperty) : Bool :=
  rs.any fun r => ((g.rb.sups.getD r #[]).push r).any fun f => g.funcRoleSet.contains f

/-- Whether a bundle `rs` has any role whose converse has a functional superrole in `g.funcRoleSet`. -/
def bundleHitsAnyInvFunc (g : UnravelGraph) (rs : Array ObjectProperty) : Bool :=
  rs.any fun r => ((g.rb.sups.getD r.converse #[]).push r.converse).any fun f => g.funcRoleSet.contains f

/-- Whether a child reached via `parentRs` reuses its parent for outgoing bundle `childRs`
    instead of spawning a fresh child (shared functional superrole `f ∈ funcRoleSet`).
    Runs in $O(|\text{parentRs}| \cdot |\text{sups}| \cdot |\text{childRs}|)$ instead of scanning all `funcRoles`. -/
def UnravelGraph.reusesParent (g : UnravelGraph) (parentRs childRs : Array ObjectProperty) : Bool :=
  parentRs.any fun r1 =>
    ((g.rb.sups.getD r1.converse #[]).push r1.converse).any fun f =>
      g.funcRoleSet.contains f && childRs.any (fun r2 => g.rb.hasSup r2 f)

private theorem reusesParent_hitsAnyInvFunc {g : UnravelGraph} {pRs cRs : Array ObjectProperty}
    (h : g.reusesParent pRs cRs = true) : bundleHitsAnyInvFunc g pRs = true := by
  unfold UnravelGraph.reusesParent at h
  obtain ⟨r1, hr1, hf⟩ := array_any_iff_u.mp h
  obtain ⟨f, hfMem, hfOk⟩ := array_any_iff_u.mp hf
  simp only [Bool.and_eq_true] at hfOk
  unfold bundleHitsAnyInvFunc
  exact array_any_iff_u.mpr ⟨r1, hr1, array_any_iff_u.mpr ⟨f, hfMem, hfOk.1⟩⟩

private theorem reusesParent_hitsAnyFunc {g : UnravelGraph} {pRs cRs : Array ObjectProperty}
    (h : g.reusesParent pRs cRs = true) : bundleHitsAnyFunc g cRs = true := by
  unfold UnravelGraph.reusesParent at h
  obtain ⟨r1, _, hf⟩ := array_any_iff_u.mp h
  obtain ⟨f, _, hfOk⟩ := array_any_iff_u.mp hf
  simp only [Bool.and_eq_true] at hfOk
  obtain ⟨r2, hr2, hsup⟩ := array_any_iff_u.mp hfOk.2
  have hfIn : f ∈ ((g.rb.sups.getD r2 #[]).push r2).toList := by
    unfold RBoxInfo.hasSup at hsup
    rcases Bool.or_eq_true _ _ |>.mp hsup with heq | hmem
    · have := beq_iff_eq.mp heq; subst this; simp
    · simp [array_contains_iff_u.mp hmem]
  unfold bundleHitsAnyFunc
  exact array_any_iff_u.mpr ⟨r2, hr2, array_any_iff_u.mpr ⟨f, hfIn, hfOk.1⟩⟩

/-- Raw tree path in `UnravelGraph`. -/
inductive RawUnravelNode (N : Nat) : Type where
  | root (h : Fin N) : RawUnravelNode N
  | child (parent : RawUnravelNode N) (pRs : Array ObjectProperty) (bIdx : Nat) (h : Fin N) : RawUnravelNode N

def RawUnravelNode.tip {N : Nat} : RawUnravelNode N → Fin N
  | .root h => h
  | .child _ _ _ h => h

/-- Validity of a tree path in `UnravelGraph g`: every step follows a bundle of `g`
    and never spawns a fresh child when functional parent-reuse applies. -/
def RawUnravelNode.Valid (g : UnravelGraph) : RawUnravelNode g.numNodes → Prop
  | .root _ => True
  | .child parent pRs bIdx h =>
    parent.Valid g ∧
    (g.bundles.getD parent.tip.val #[])[bIdx]? = some (pRs, h.val) ∧
    match parent with
    | .root _ => True
    | .child _ gpRs _ _ => g.reusesParent gpRs pRs = false

/-- Infinite unravelled tree domain for `g`. -/
abbrev UnravelNode (g : UnravelGraph) : Type :=
  { x : RawUnravelNode g.numNodes // x.Valid g }

def UnravelNode.tip {g : UnravelGraph} (x : UnravelNode g) : Fin g.numNodes :=
  x.val.tip

def UnravelNode.mkRoot {g : UnravelGraph} (h : Fin g.numNodes) : UnravelNode g :=
  ⟨.root h, trivial⟩

/-- Base single-step edge relation on the infinite unravelled tree `UnravelNode g`. -/
def UnravelGraph.baseEdge (g : UnravelGraph) (r : ObjectProperty) (x y : UnravelNode g) : Prop :=
  -- (1) Parent -> Child
  (∃ pRs bIdx h, y.val = .child x.val pRs bIdx h ∧ r ∈ pRs.toList) ∨
  -- (2) Child -> Parent functional reuse
  (∃ pRs bIdx h, x.val = .child y.val pRs bIdx h ∧
    ∃ rs k, (rs, k) ∈ (g.bundles.getD h.val #[]).toList ∧
      g.reusesParent pRs rs = true ∧ r ∈ rs.toList) ∨
  -- (3) Self-loop
  (x = y ∧ r ∈ (g.selfLoops.getD x.tip.val #[]).toList)

/-- Finite projected base edge relation on context IDs `Fin g.numNodes`. -/
def UnravelGraph.projBase (g : UnravelGraph) (r : ObjectProperty) (u v : Fin g.numNodes) : Prop :=
  (∃ rs, (rs, v.val) ∈ (g.bundles.getD u.val #[]).toList ∧ r ∈ rs.toList) ∨
  (∃ pRs, (pRs, u.val) ∈ (g.bundles.getD v.val #[]).toList ∧
    ∃ rs k, (rs, k) ∈ (g.bundles.getD u.val #[]).toList ∧
      g.reusesParent pRs rs = true ∧ r ∈ rs.toList) ∨
  (u = v ∧ r ∈ (g.selfLoops.getD u.val #[]).toList)

private theorem tip_baseEdge {g : UnravelGraph} {r : ObjectProperty} {x y : UnravelNode g}
    (h : g.baseEdge r x y) : g.projBase r x.tip y.tip := by
  rcases h with ⟨pRs, bIdx, h, hyEq, hr⟩ | ⟨pRs, bIdx, h, hxEq, rs, k, hbk, hreu, hr⟩ | ⟨rfl, hr⟩
  · left
    have hvy := y.property
    rw [hyEq] at hvy
    have htip : y.tip = h := by simp [UnravelNode.tip, hyEq, RawUnravelNode.tip]
    rw [htip]
    exact ⟨pRs, mem_of_getElem?_u hvy.2.1, hr⟩
  · right; left
    have hvx := x.property
    rw [hxEq] at hvx
    have htip : x.tip = h := by simp [UnravelNode.tip, hxEq, RawUnravelNode.tip]
    rw [htip]
    exact ⟨pRs, mem_of_getElem?_u hvx.2.1, rs, k, hbk, hreu, hr⟩
  · right; right; exact ⟨rfl, hr⟩

/-- Infinite `Interpretation dm` induced by `UnravelGraph g` under ontology `o`. -/
def UnravelGraph.toInterpretation (o : Ontology) (g : UnravelGraph) (dm : DatatypeMap)
    (hne : 0 < g.numNodes) : Interpretation dm where
  Object := UnravelNode g
  objectNonempty := ⟨UnravelNode.mkRoot ⟨0, hne⟩⟩
  Data := Option dm.Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := fun h => Option.some.inj h
  classes c x := g.hasCls c x.tip.val = true
  objectProperties p x y :=
    if p = topObjectProperty then True
    else if p = bottomObjectProperty then False
    else RBoxClosure o g.baseEdge (.named p) x y
  dataProperties p _ _ := p = topDataProperty
  individuals _ := UnravelNode.mkRoot ⟨0, hne⟩
  datatypes r y :=
    if r = literalDatatype then True
    else match y with
      | some v => dm.valueSpace r v
      | none => False
  literalValue l := dm.lexicalValue l
  lexicalAgreement _ _ h := h
  named _ := True
  namedIndividual _ := trivial
  thingExt _ := by simp [UnravelGraph.hasCls]
  nothingExt _ := by simp [UnravelGraph.hasCls, thing, nothing]
  topObjectExt _ _ := by simp
  bottomObjectExt _ _ := by simp [topObjectProperty, bottomObjectProperty]
  topDataExt _ _ := rfl
  bottomDataExt _ _ h := by simp [topDataProperty, bottomDataProperty] at h
  literalDatatypeExt _ := by simp
  datatypeAgreement r hr y := by
    have hne' : r ≠ literalDatatype := fun he => dm.literal_not_builtin (he ▸ hr)
    simp only [hne', ↓reduceIte]
    cases y with
    | none => simp
    | some v =>
      constructor
      · intro hv; exact ⟨v, hv, rfl⟩
      · rintro ⟨v', hv', heq⟩; cases Option.some.inj heq; exact hv'

private theorem objectHolds_unravel_iff {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph}
    (hne : 0 < g.numNodes) (hnoBot : ∀ r x y, RBoxClosure o g.baseEdge r x y →
      Profile.objPropIRI r ≠ bottomObjectProperty)
    (r : ObjectProperty) (x y : UnravelNode g) :
    objectHolds (g.toInterpretation o dm hne) r x y ↔
      RBoxClosure o g.baseEdge r x y := by
  cases r with
  | named p =>
    simp only [objectHolds, UnravelGraph.toInterpretation]
    by_cases ht : p = topObjectProperty
    · subst ht; simp only [↓reduceIte, true_iff]; exact .top
    · by_cases hb : p = bottomObjectProperty
      · subst hb; simp only [ht, ↓reduceIte, false_iff]
        intro h; exact hnoBot _ _ _ h rfl
      · simp [ht, hb]
  | inverse p =>
    simp only [objectHolds, UnravelGraph.toInterpretation]
    by_cases ht : p = topObjectProperty
    · subst ht; simp only [↓reduceIte, true_iff]; exact .conv .top
    · by_cases hb : p = bottomObjectProperty
      · subst hb; simp only [ht, ↓reduceIte, false_iff]
        intro h; exact hnoBot _ _ _ h rfl
      · simp only [ht, hb, ↓reduceIte]
        exact rboxClosure_converse_iff.symm

/-! ### 4. Graph Consistency Checker (`checkUnravelConsistent`) -/

/-- Check structural consistency of `UnravelGraph g` and its inverted indices (`clsNodes`,
    `inBundles`, `projOut`, `projIn`) in parallel $O(|G| + |E|)$. -/
def checkUnravelConsistent (o : Ontology) (g : UnravelGraph) (numWorkers : Nat := 8) : Bool :=
  0 < g.numNodes &&
  g.nodeClasses.size == g.numNodes &&
  g.bundles.size == g.numNodes &&
  g.selfLoops.size == g.numNodes &&
  g.projOut.size == g.numNodes &&
  g.projIn.size == g.numNodes &&
  g.inBundles.size == g.numNodes &&
  checkRBoxInfo o g.rb &&
  allRangePar g.numNodes (fun h =>
    -- (1) Every class in `nodeClasses[h]` is indexed in `clsNodes`
    let clsOk := (g.nodeClasses.getD h {}).toList.all fun c =>
      c == thing || c == nothing || binSearchContains (g.clsNodes.getD c #[]) h
    -- (2) Every bundle `(rs, k)` of `h` has `k < numNodes`, no `bottomObjectProperty`,
    --     is indexed in `inBundles[k]` when `bundleHitsAnyInvFunc`, and is indexed in `projOut`/`projIn`
    let bndOk := (g.bundles.getD h #[]).all fun (rs, k) =>
      k < g.numNodes &&
      (!bundleHitsAnyInvFunc g rs || (g.inBundles.getD k #[]).contains (h, rs)) &&
      rs.all fun r =>
        Profile.objPropIRI r != bottomObjectProperty &&
        binSearchContains ((g.projOut.getD h {}).getD r #[]) k &&
        binSearchContains ((g.projIn.getD k {}).getD r #[]) h &&
        binSearchContains ((g.projOut.getD k {}).getD r.converse #[]) h &&
        binSearchContains ((g.projIn.getD h {}).getD r.converse #[]) k
    -- (3) Every functional reuse `(p, pRs) ∈ inBundles[h]` + `(rs, _) ∈ bundles[h]` is indexed
    let reuseOk := (g.bundles.getD h #[]).all fun (rs, _) =>
      !bundleHitsAnyFunc g rs ||
      (g.inBundles.getD h #[]).all fun (p, pRs) =>
        !g.reusesParent pRs rs ||
        rs.all fun r =>
          binSearchContains ((g.projOut.getD h {}).getD r #[]) p &&
          binSearchContains ((g.projIn.getD p {}).getD r #[]) h &&
          binSearchContains ((g.projOut.getD p {}).getD r.converse #[]) h &&
          binSearchContains ((g.projIn.getD h {}).getD r.converse #[]) p
    -- (4) Every self-loop `r ∈ selfLoops[h]` is non-bottom and indexed in `projOut`/`projIn`
    let selfOk := (g.selfLoops.getD h #[]).all fun r =>
      Profile.objPropIRI r != bottomObjectProperty &&
      binSearchContains ((g.projOut.getD h {}).getD r #[]) h &&
      binSearchContains ((g.projIn.getD h {}).getD r #[]) h &&
      binSearchContains ((g.projOut.getD h {}).getD r.converse #[]) h &&
      binSearchContains ((g.projIn.getD h {}).getD r.converse #[]) h
    clsOk && bndOk && reuseOk && selfOk) numWorkers

private theorem checkUnravelConsistent_noBot {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) :
    ∀ (r : ObjectProperty) (x y : UnravelNode g), RBoxClosure o g.baseEdge r x y →
      Profile.objPropIRI r ≠ bottomObjectProperty := by
  unfold checkUnravelConsistent at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allRangePar_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hrb⟩, hnodes⟩ := hc
  have haxAll : ∀ ax ∈ o,
      (match ax with
       | .subObjectProperty _ s => Profile.objPropIRI s != bottomObjectProperty
       | .equivalentObjectProperties rs => rs.all fun r => Profile.objPropIRI r != bottomObjectProperty
       | .inverseObjectProperties r s =>
         Profile.objPropIRI r != bottomObjectProperty && Profile.objPropIRI s != bottomObjectProperty
       | .symmetricObjectProperty r => Profile.objPropIRI r != bottomObjectProperty
       | .transitiveObjectProperty r => Profile.objPropIRI r != bottomObjectProperty
       | .subObjectPropertyChain _ s => Profile.objPropIRI s != bottomObjectProperty
       | .reflexiveObjectProperty r => Profile.objPropIRI r != bottomObjectProperty
       | _ => true) = true := by
    unfold checkRBoxInfo at hrb
    simp only [Bool.and_eq_true] at hrb
    have := array_all_iff_u.mp hrb.2
    intro ax hax
    have h1 := this ax (by simpa using hax)
    cases ax with
    | subObjectProperty _ _ => simp only [Bool.and_eq_true] at h1; exact h1.1.1
    | equivalentObjectProperties rs =>
      simp only [List.all_eq_true, Bool.and_eq_true] at h1 ⊢
      intro r hr; exact (h1 r hr).1
    | inverseObjectProperties _ _ =>
      simp only [Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1.1.1.1.1, h1.1.1.1.1.2⟩
    | symmetricObjectProperty _ => simp only [Bool.and_eq_true] at h1; exact h1.1.1
    | transitiveObjectProperty _ => simp only [Bool.and_eq_true] at h1; exact h1.1.1
    | subObjectPropertyChain _ _ => simp only [Bool.and_eq_true] at h1; exact h1.1
    | reflexiveObjectProperty _ => simp only [Bool.and_eq_true] at h1; exact h1.1.1
    | _ => rfl
  intro r x y hrel
  induction hrel with
  | @base r0 x0 y0 hb =>
    rcases hb with ⟨pRs, bIdx, h, hyEq, hr⟩ | ⟨pRs, bIdx, h, hxEq, rs, k, hbk, _, hr⟩ | ⟨rfl, hr⟩
    · have hvy := y0.property
      rw [hyEq] at hvy
      have hbnd := (hnodes x0.tip.val x0.tip.isLt).1.1.2
      have hitem := array_all_iff_u.mp hbnd (pRs, h.val) (mem_of_getElem?_u hvy.2.1)
      simp only [Bool.and_eq_true] at hitem
      have hrOk := array_all_iff_u.mp hitem.2 r0 hr
      simp only [Bool.and_eq_true, bne_iff_ne] at hrOk
      exact hrOk.1.1.1.1
    · have hbnd := (hnodes h.val h.isLt).1.1.2
      have hitem := array_all_iff_u.mp hbnd (rs, k) hbk
      simp only [Bool.and_eq_true] at hitem
      have hrOk := array_all_iff_u.mp hitem.2 r0 hr
      simp only [Bool.and_eq_true, bne_iff_ne] at hrOk
      exact hrOk.1.1.1.1
    · have hself := (hnodes x0.tip.val x0.tip.isLt).2
      have hrOk := array_all_iff_u.mp hself r0 hr
      simp only [Bool.and_eq_true, bne_iff_ne] at hrOk
      exact hrOk.1.1.1.1
  | @conv r0 _ _ _ ih =>
    cases r0 <;> exact ih
  | top => simp [Profile.objPropIRI, topObjectProperty, bottomObjectProperty]
  | sub hax _ _ => exact bne_iff_ne.mp (haxAll _ hax)
  | equiv hax _ h2 _ _ =>
    have := List.all_eq_true.mp (haxAll _ hax) _ h2
    exact bne_iff_ne.mp this
  | inv_lr hax _ _ => exact bne_iff_ne.mp ((Bool.and_eq_true _ _).mp (haxAll _ hax)).2
  | inv_rl hax _ _ => exact bne_iff_ne.mp ((Bool.and_eq_true _ _).mp (haxAll _ hax)).1
  | symm hax _ _ => exact bne_iff_ne.mp (haxAll _ hax)
  | trans hax _ _ _ _ => exact bne_iff_ne.mp (haxAll _ hax)
  | chain1 hax _ _ => exact bne_iff_ne.mp (haxAll _ hax)
  | chain0 hax => exact bne_iff_ne.mp (haxAll _ hax)
  | refl hax => exact bne_iff_ne.mp (haxAll _ hax)

private theorem checkUnravelConsistent_rb {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) : checkRBoxInfo o g.rb = true := by
  unfold checkUnravelConsistent at hc
  simp only [Bool.and_eq_true] at hc
  exact hc.1.2

private theorem checkUnravelConsistent_hne {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) : 0 < g.numNodes := by
  unfold checkUnravelConsistent at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.1.1.1.1.1.1.1

private theorem checkUnravelConsistent_cls_mem {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) {c : IRI} {h : Nat}
    (hh : h < g.numNodes) (hct : (g.nodeClasses.getD h {}).contains c = true)
    (hnt : c ≠ thing) (hnn : c ≠ nothing) :
    h ∈ (g.clsNodes.getD c #[]).toList := by
  unfold checkUnravelConsistent at hc
  simp only [Bool.and_eq_true, allRangePar_iff] at hc
  have h1 := (hc.2 h hh).1.1.1
  have h2 := List.all_eq_true.mp h1 c (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hct))
  simp only [Bool.or_eq_true, beq_iff_eq] at h2
  rcases h2 with (rfl | rfl) | hbin
  · exact absurd rfl hnt
  · exact absurd rfl hnn
  · exact binSearchContains_mem hbin

private theorem checkUnravelConsistent_inBundle {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) {p k : Nat} {rs : Array ObjectProperty}
    (hp : p < g.numNodes) (hmem : (rs, k) ∈ (g.bundles.getD p #[]).toList) :
    k < g.numNodes ∧ (bundleHitsAnyInvFunc g rs = true → (p, rs) ∈ (g.inBundles.getD k #[]).toList) := by
  unfold checkUnravelConsistent at hc
  simp only [Bool.and_eq_true, allRangePar_iff] at hc
  have h1 := (hc.2 p hp).1.1.2
  have h2 := array_all_iff_u.mp h1 (rs, k) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h2
  refine ⟨h2.1.1, fun hinv => ?_⟩
  rcases h2.1.2 with hfalse | hcon
  · rw [hinv] at hfalse; cases hfalse
  · exact array_contains_iff_u.mp hcon

private theorem checkUnravelConsistent_proj {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) {r : ObjectProperty} {u v : Fin g.numNodes}
    (hp : g.projBase r u v) :
    v.val ∈ ((g.projOut.getD u.val {}).getD r #[]).toList ∧
    u.val ∈ ((g.projIn.getD v.val {}).getD r #[]).toList ∧
    u.val ∈ ((g.projOut.getD v.val {}).getD r.converse #[]).toList ∧
    v.val ∈ ((g.projIn.getD u.val {}).getD r.converse #[]).toList := by
  have hc0 := hc
  unfold checkUnravelConsistent at hc
  simp only [Bool.and_eq_true, allRangePar_iff] at hc
  rcases hp with ⟨rs, hbk, hr⟩ | ⟨pRs, hpb, rs, k, hbk, hreu, hr⟩ | ⟨rfl, hr⟩
  · have h1 := array_all_iff_u.mp (hc.2 u.val u.isLt).1.1.2 (rs, v.val) hbk
    simp only [Bool.and_eq_true] at h1
    have h2 := array_all_iff_u.mp h1.2 r hr
    simp only [Bool.and_eq_true] at h2
    exact ⟨binSearchContains_mem h2.1.1.1.2, binSearchContains_mem h2.1.1.2,
           binSearchContains_mem h2.1.2, binSearchContains_mem h2.2⟩
  · have hin : (v.val, pRs) ∈ (g.inBundles.getD u.val #[]).toList :=
      (checkUnravelConsistent_inBundle hc0 v.isLt hpb).2 (reusesParent_hitsAnyInvFunc hreu)
    have h1 := array_all_iff_u.mp (hc.2 u.val u.isLt).1.2 (rs, k) hbk
    have hbf := reusesParent_hitsAnyFunc hreu
    simp only [Bool.or_eq_true, Bool.not_eq_true', hbf, Bool.true_eq_false, false_or] at h1
    have h2 := array_all_iff_u.mp h1 (v.val, pRs) hin
    simp only [Bool.or_eq_true, Bool.not_eq_true', hreu, Bool.true_eq_false, false_or] at h2
    have h3 := array_all_iff_u.mp h2 r hr
    simp only [Bool.and_eq_true] at h3
    exact ⟨binSearchContains_mem h3.1.1.1, binSearchContains_mem h3.1.1.2,
           binSearchContains_mem h3.1.2, binSearchContains_mem h3.2⟩
  · have h1 := array_all_iff_u.mp (hc.2 u.val u.isLt).2 r hr
    simp only [Bool.and_eq_true] at h1
    exact ⟨binSearchContains_mem h1.1.1.1.2, binSearchContains_mem h1.1.1.2,
           binSearchContains_mem h1.1.2, binSearchContains_mem h1.2⟩

/-! ### 5. Infinite-Tree Functionality Checker (`checkFuncOnGraph`) -/

def bundleHitsFunc (rb : RBoxInfo) (f : ObjectProperty) (rs : Array ObjectProperty) : Bool :=
  rs.any fun r => rb.hasSup r f

def bundleHitsInvFunc (rb : RBoxInfo) (f : ObjectProperty) (rs : Array ObjectProperty) : Bool :=
  rs.any fun r => rb.hasSup r.converse f

private theorem bundleHitsInvFunc_hitsAnyInvFunc {g : UnravelGraph} {f : ObjectProperty}
    {rs : Array ObjectProperty} (hfSet : g.funcRoleSet.contains f = true)
    (h : bundleHitsInvFunc g.rb f rs = true) : bundleHitsAnyInvFunc g rs = true := by
  unfold bundleHitsInvFunc at h
  obtain ⟨r, hr, hsup⟩ := array_any_iff_u.mp h
  have hfIn : f ∈ ((g.rb.sups.getD r.converse #[]).push r.converse).toList := by
    unfold RBoxInfo.hasSup at hsup
    rcases Bool.or_eq_true _ _ |>.mp hsup with heq | hmem
    · have := beq_iff_eq.mp heq; subst this; simp
    · simp [array_contains_iff_u.mp hmem]
  unfold bundleHitsAnyInvFunc
  exact array_any_iff_u.mpr ⟨r, hr, array_any_iff_u.mpr ⟨f, hfIn, hfSet⟩⟩

/-- Whether child `k` reached via `pRs` could reuse its parent along a role whose converse hits `f`. -/
def childCanReuseInvFunc (g : UnravelGraph) (f : ObjectProperty) (fSubs : Array ObjectProperty)
    (pRs : Array ObjectProperty) (k : Nat) : Bool :=
  bundleHitsAnyInvFunc g pRs &&
  fSubs.any (fun r0 => !((g.projOut.getD k {}).getD r0.converse #[]).isEmpty) &&
  (g.bundles.getD k #[]).any fun (crs, _) =>
    g.reusesParent pRs crs && bundleHitsInvFunc g.rb f crs

/-- Whether a bundle `(rs, k)` of `h` can yield an `f`-edge from `x` (tip `h`) to its child `y`. -/
def bundleYieldsChildFunc (g : UnravelGraph) (f : ObjectProperty) (fSubs : Array ObjectProperty)
    (b : Array ObjectProperty × Nat) : Bool :=
  bundleHitsFunc g.rb f b.1 || childCanReuseInvFunc g f fSubs b.1 b.2

/-- Check `FunctionalObjectProperty f` on the entire infinite tree `UnravelNode g`.
    Skips all nodes `h` with no projected `f`-edge in $O(|\text{subs}(f)|)$. -/
def checkFuncOnGraph (g : UnravelGraph) (f : ObjectProperty) : Bool :=
  g.funcRoleSet.contains f &&
  isSimpleRole g.rb f &&
  let fSubs := (g.rb.subs.getD f #[]).push f
  allRangeSeq (fun h =>
    if !fSubs.any (fun r0 => !((g.projOut.getD h {}).getD r0 #[]).isEmpty) then true
    else
      ((g.selfLoops.getD h #[]).all fun r =>
        !g.rb.hasSup r f && !g.rb.hasSup r.converse f) &&
      ((g.bundles.getD h #[]).foldl (fun cnt b => if bundleYieldsChildFunc g f fSubs b then cnt + 1 else cnt) 0 ≤ 1) &&
      ((g.inBundles.getD h #[]).all fun (_, pRs) =>
        !(bundleHitsInvFunc g.rb f pRs ||
          (g.bundles.getD h #[]).any fun (crs, _) => g.reusesParent pRs crs && bundleHitsFunc g.rb f crs) ||
        (g.bundles.getD h #[]).all fun b =>
          g.reusesParent pRs b.1 || !bundleYieldsChildFunc g f fSubs b)) 0 g.numNodes

private theorem foldl_count_unique {α : Type} {xs : Array α} {p : α → Bool}
    (hle : xs.foldl (fun cnt b => if p b then cnt + 1 else cnt) 0 ≤ 1)
    {i j : Nat} (hi : i < xs.size) (hj : j < xs.size)
    (hpi : p xs[i] = true) (hpj : p xs[j] = true) : i = j := by
  have hcnt : ∀ (L : List α) (acc : Nat),
      L.foldl (fun cnt b => if p b then cnt + 1 else cnt) acc = acc + (L.filter p).length := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons a tl ih =>
      intro acc
      simp only [List.foldl_cons, List.filter_cons, ih]
      cases p a <;> simp <;> omega
  rw [← Array.foldl_toList, hcnt, Nat.zero_add] at hle
  -- If `i ≠ j`, the filter has length ≥ 2
  apply Classical.byContradiction
  intro hne
  have h2 : ∀ (L : List α) (a b : Nat) (ha : a < L.length) (hb : b < L.length), a < b →
      p (L[a]'ha) = true → p (L[b]'hb) = true → 2 ≤ (L.filter p).length := by
    intro L
    induction L with
    | nil => intro a _ ha; cases ha
    | cons hd tl ih =>
      intro a b ha hb hlt hpa hpb
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          simp only [List.getElem_cons_zero] at hpa
          simp only [List.getElem_cons_succ] at hpb
          simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons]
          have hb' : b' < tl.length := by simpa using hb
          have hmem : tl[b']'hb' ∈ tl.filter p :=
            List.mem_filter.mpr ⟨List.getElem_mem hb', hpb⟩
          have hpos : 0 < (tl.filter p).length := List.length_pos_of_mem hmem
          omega
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          simp only [List.getElem_cons_succ] at hpa hpb
          have hsub := ih a' b' (by simpa using ha) (by simpa using hb) (by omega) hpa hpb
          simp only [List.filter_cons]
          cases p hd <;> simp <;> omega
  have hi' : i < xs.toList.length := by simpa using hi
  have hj' : j < xs.toList.length := by simpa using hj
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := h2 xs.toList i j hi' hj' hlt hpi hpj; omega
  · have := h2 xs.toList j i hj' hi' hgt hpj hpi; omega

private theorem array_not_isEmpty_of_mem {α : Type} {xs : Array α} {a : α}
    (h : a ∈ xs.toList) : (!xs.isEmpty) = true := by
  cases xs with
  | mk l =>
    cases l with
    | nil => cases h
    | cons _ _ => rfl

/-- Soundness of `checkFuncOnGraph`: `f` is functional across the entire infinite tree `UnravelNode g`. -/
theorem checkFuncOnGraph_sound {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) {f : ObjectProperty}
    (hf : checkFuncOnGraph g f = true) :
    ∀ x y₁ y₂ : UnravelNode g,
      RBoxClosure o g.baseEdge f x y₁ → RBoxClosure o g.baseEdge f x y₂ → y₁ = y₂ := by
  have hrb := checkUnravelConsistent_rb hc
  unfold checkFuncOnGraph at hf
  dsimp only at hf
  simp only [Bool.and_eq_true, allRangeSeq_iff] at hf
  obtain ⟨⟨hfSet, hsimp⟩, hnodes⟩ := hf
  let fSubs := (g.rb.subs.getD f #[]).push f
  have hfSubMem : ∀ r, g.rb.hasSup r f = true → r ∈ fSubs.toList := by
    intro r hr
    rcases g.rb.subs_complete hrb hr with rfl | hsub
    · simp [fSubs]
    · simp [fSubs, hsub]
  have hhasProj : ∀ (x y : UnravelNode g), RBoxClosure o g.baseEdge f x y →
      fSubs.any (fun r0 => !((g.projOut.getD x.tip.val {}).getD r0 #[]).isEmpty) = true := by
    intro x y hrel
    obtain ⟨r, hrSup, hdir⟩ := (rboxClosure_simple hrb hsimp hrel).1 (g.rb.hasSup_refl f)
    refine array_any_iff_u.mpr ⟨r, hfSubMem r hrSup, ?_⟩
    rcases hdir with hfwd | hbwd
    · exact array_not_isEmpty_of_mem (checkUnravelConsistent_proj hc (tip_baseEdge hfwd)).1
    · have hp := (checkUnravelConsistent_proj hc (tip_baseEdge hbwd)).2.2.1
      rw [objectProperty_converse_converse] at hp
      exact array_not_isEmpty_of_mem hp
  have hnodeActive : ∀ (x y : UnravelNode g), RBoxClosure o g.baseEdge f x y →
      (((g.selfLoops.getD x.tip.val #[]).all fun r => !g.rb.hasSup r f && !g.rb.hasSup r.converse f) = true ∧
       ((g.bundles.getD x.tip.val #[]).foldl (fun cnt b => if bundleYieldsChildFunc g f fSubs b then cnt + 1 else cnt) 0 ≤ 1)) ∧
      ((g.inBundles.getD x.tip.val #[]).all fun (_, pRs) =>
        !(bundleHitsInvFunc g.rb f pRs ||
          (g.bundles.getD x.tip.val #[]).any fun (crs, _) => g.reusesParent pRs crs && bundleHitsFunc g.rb f crs) ||
        (g.bundles.getD x.tip.val #[]).all fun b =>
          g.reusesParent pRs b.1 || !bundleYieldsChildFunc g f fSubs b) = true := by
    intro x y hrel
    have hact := hhasProj x y hrel
    dsimp only [fSubs] at hact
    have hn := hnodes x.tip.val (Nat.zero_le _) x.tip.isLt
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact hn
  -- Classify any `f`-neighbor `y` of `x` as either `parent` (when `x = child`) or a unique child `bIdx`
  have hclassify : ∀ (x y : UnravelNode g), RBoxClosure o g.baseEdge f x y →
      (∃ (pRs : Array ObjectProperty) (bIdx : Nat) (hx : Fin g.numNodes),
        x.val = .child y.val pRs bIdx hx ∧
        (bundleHitsInvFunc g.rb f pRs = true ∨
         (g.bundles.getD hx.val #[]).any (fun (crs, _) => g.reusesParent pRs crs && bundleHitsFunc g.rb f crs) = true)) ∨
      (∃ (cRs : Array ObjectProperty) (bIdx : Nat) (hy : Fin g.numNodes),
        y.val = .child x.val cRs bIdx hy ∧
        bundleYieldsChildFunc g f fSubs (cRs, hy.val) = true) := by
    intro x y hrel
    obtain ⟨r, hrSup, hdir⟩ := (rboxClosure_simple hrb hsimp hrel).1 (g.rb.hasSup_refl f)
    have hselfNo := (hnodeActive x y hrel).1.1
    rcases hdir with hfwd | hbwd
    · rcases hfwd with ⟨cRs, bIdx, hy, hyEq, hrIn⟩ | ⟨pRs, bIdx, hx, hxEq, rs, k, hbk, hreu, hrIn⟩ | ⟨rfl, hrIn⟩
      · right
        refine ⟨cRs, bIdx, hy, hyEq, ?_⟩
        unfold bundleYieldsChildFunc bundleHitsFunc
        simp only [Bool.or_eq_true]
        left
        exact array_any_iff_u.mpr ⟨r, hrIn, hrSup⟩
      · left
        refine ⟨pRs, bIdx, hx, hxEq, .inr ?_⟩
        exact array_any_iff_u.mpr ⟨(rs, k), hbk, by
          simp only [Bool.and_eq_true, hreu, true_and]
          exact array_any_iff_u.mpr ⟨r, hrIn, hrSup⟩⟩
      · have hbad := array_all_iff_u.mp hselfNo r hrIn
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbad
        rw [hrSup] at hbad; cases hbad.1
    · rcases hbwd with ⟨pRs, bIdx, hx, hxEq, hrIn⟩ | ⟨cRs, bIdx, hy, hyEq, rs, k, hbk, hreu, hrIn⟩ | ⟨rfl, hrIn⟩
      · left
        refine ⟨pRs, bIdx, hx, hxEq, .inl ?_⟩
        exact array_any_iff_u.mpr ⟨r.converse, hrIn, by
          simpa [objectProperty_converse_converse] using hrSup⟩
      · right
        refine ⟨cRs, bIdx, hy, hyEq, ?_⟩
        unfold bundleYieldsChildFunc childCanReuseInvFunc
        simp only [Bool.or_eq_true, Bool.and_eq_true]
        right
        have hyTip : y.tip = hy := by simp [UnravelNode.tip, hyEq, RawUnravelNode.tip]
        have hpOut := (checkUnravelConsistent_proj hc (tip_baseEdge (.inr (.inl ⟨cRs, bIdx, hy, hyEq, rs, k, hbk, hreu, hrIn⟩)))).1
        rw [hyTip] at hpOut
        refine ⟨⟨reusesParent_hitsAnyInvFunc hreu,
                 array_any_iff_u.mpr ⟨r, hfSubMem r hrSup, array_not_isEmpty_of_mem hpOut⟩⟩, ?_⟩
        exact array_any_iff_u.mpr ⟨(rs, k), hbk, by
          simp only [Bool.and_eq_true, hreu, true_and]
          exact array_any_iff_u.mpr ⟨r.converse, hrIn, by
            simpa [objectProperty_converse_converse] using hrSup⟩⟩
      · have hbad := array_all_iff_u.mp hselfNo r.converse hrIn
        simp only [Bool.and_eq_true, Bool.not_eq_true', objectProperty_converse_converse] at hbad
        rw [hrSup] at hbad; cases hbad.2
  have hparInv : ∀ {hx : Fin g.numNodes} {pRs : Array ObjectProperty},
      (bundleHitsInvFunc g.rb f pRs = true ∨
       (g.bundles.getD hx.val #[]).any (fun (crs, _) => g.reusesParent pRs crs && bundleHitsFunc g.rb f crs) = true) →
      bundleHitsAnyInvFunc g pRs = true := by
    intro hx pRs hpar
    rcases hpar with h1 | h2
    · exact bundleHitsInvFunc_hitsAnyInvFunc hfSet h1
    · obtain ⟨⟨crs, _⟩, _, hok⟩ := array_any_iff_u.mp h2
      simp only [Bool.and_eq_true] at hok
      exact reusesParent_hitsAnyInvFunc hok.1
  intro x y₁ y₂ h1 h2
  have hnx := hnodeActive x y₁ h1
  rcases hclassify x y₁ h1 with ⟨pRs1, bIdx1, hx1, hxEq1, hpar1⟩ | ⟨cRs1, bIdx1, hy1, hyEq1, hch1⟩
  · rcases hclassify x y₂ h2 with ⟨pRs2, bIdx2, hx2, hxEq2, _⟩ | ⟨cRs2, bIdx2, hy2, hyEq2, hch2⟩
    · rw [hxEq1] at hxEq2
      have hval : y₁.val = y₂.val := by injection hxEq2
      exact Subtype.ext hval
    · have hvx := x.property; rw [hxEq1] at hvx
      have hvy2 := y₂.property; rw [hyEq2] at hvy2
      have hxtip : x.tip = hx1 := by simp [UnravelNode.tip, hxEq1, RawUnravelNode.tip]
      have hinP : (y₁.tip.val, pRs1) ∈ (g.inBundles.getD hx1.val #[]).toList :=
        (checkUnravelConsistent_inBundle hc y₁.tip.isLt (mem_of_getElem?_u hvx.2.1)).2 (hparInv hpar1)
      rw [hxtip] at hnx
      have hparOk := array_all_iff_u.mp hnx.2 (y₁.tip.val, pRs1) hinP
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hparOk
      have hparTrue : (bundleHitsInvFunc g.rb f pRs1 ||
          (g.bundles.getD hx1.val #[]).any fun (crs, _) => g.reusesParent pRs1 crs && bundleHitsFunc g.rb f crs) = true := by
        simp only [Bool.or_eq_true]; exact hpar1
      rcases hparOk with hfalse | hallB
      · rw [hparTrue] at hfalse; cases hfalse
      · have hget2 := hvy2.2.1
        rw [show x.val.tip = hx1 from hxtip] at hget2
        have hbMem : (cRs2, hy2.val) ∈ (g.bundles.getD hx1.val #[]).toList := mem_of_getElem?_u hget2
        have hok := array_all_iff_u.mp hallB (cRs2, hy2.val) hbMem
        have hnotReu := hvy2.2.2
        rw [hxEq1] at hnotReu
        simp only [Bool.or_eq_true, Bool.not_eq_true', hnotReu, hch2] at hok
        cases hok <;> cases ‹_›
  · rcases hclassify x y₂ h2 with ⟨pRs2, bIdx2, hx2, hxEq2, hpar2⟩ | ⟨cRs2, bIdx2, hy2, hyEq2, hch2⟩
    · have hvx := x.property; rw [hxEq2] at hvx
      have hvy1 := y₁.property; rw [hyEq1] at hvy1
      have hxtip : x.tip = hx2 := by simp [UnravelNode.tip, hxEq2, RawUnravelNode.tip]
      have hinP : (y₂.tip.val, pRs2) ∈ (g.inBundles.getD hx2.val #[]).toList :=
        (checkUnravelConsistent_inBundle hc y₂.tip.isLt (mem_of_getElem?_u hvx.2.1)).2 (hparInv hpar2)
      rw [hxtip] at hnx
      have hparOk := array_all_iff_u.mp hnx.2 (y₂.tip.val, pRs2) hinP
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hparOk
      have hparTrue : (bundleHitsInvFunc g.rb f pRs2 ||
          (g.bundles.getD hx2.val #[]).any fun (crs, _) => g.reusesParent pRs2 crs && bundleHitsFunc g.rb f crs) = true := by
        simp only [Bool.or_eq_true]; exact hpar2
      rcases hparOk with hfalse | hallB
      · rw [hparTrue] at hfalse; cases hfalse
      · have hget1 := hvy1.2.1
        rw [show x.val.tip = hx2 from hxtip] at hget1
        have hbMem : (cRs1, hy1.val) ∈ (g.bundles.getD hx2.val #[]).toList := mem_of_getElem?_u hget1
        have hok := array_all_iff_u.mp hallB (cRs1, hy1.val) hbMem
        have hnotReu := hvy1.2.2
        rw [hxEq2] at hnotReu
        simp only [Bool.or_eq_true, Bool.not_eq_true', hnotReu, hch1] at hok
        cases hok <;> cases ‹_›
    · have hvy1 := y₁.property; rw [hyEq1] at hvy1
      have hvy2 := y₂.property; rw [hyEq2] at hvy2
      have hget1 : (g.bundles.getD x.tip.val #[])[bIdx1]? = some (cRs1, hy1.val) := hvy1.2.1
      have hget2 : (g.bundles.getD x.tip.val #[])[bIdx2]? = some (cRs2, hy2.val) := hvy2.2.1
      obtain ⟨hlt1, heq1⟩ := Array.getElem?_eq_some_iff.mp hget1
      obtain ⟨hlt2, heq2⟩ := Array.getElem?_eq_some_iff.mp hget2
      have hbi : bIdx1 = bIdx2 :=
        foldl_count_unique hnx.1.2 hlt1 hlt2 (heq1 ▸ hch1) (heq2 ▸ hch2)
      subst hbi
      rw [hget1] at hget2
      have hpair := Option.some.inj hget2
      have hcEq : cRs1 = cRs2 := congrArg Prod.fst hpair
      have hhEq : hy1.val = hy2.val := congrArg Prod.snd hpair
      subst hcEq
      have hhy : hy1 = hy2 := Fin.ext hhEq
      subst hhy
      exact Subtype.ext (hyEq1.trans hyEq2.symm)

/-! ### 6. Verified Backward Reachability & `mustHold` / `mayHold` Abstract Evaluator -/

/-- Fast 1-set backward reachability for transitive roles `r ∈ g.rb.transRoles`
    (exact over `RBoxClosure o g.projBase`, avoiding per-subrole HashSet duplication). -/
def computeBackwardReachTrans (g : UnravelGraph) (r : ObjectProperty)
    (targets : Array Nat) : Std.HashSet Nat := Id.run do
  let relRoles := (g.rb.subs.getD r #[]).push r
  let mut relSet : Std.HashSet ObjectProperty := {}
  for s in relRoles do relSet := relSet.insert s
  let mut reach : Std.HashSet Nat := {}
  let mut queue : Array Nat := #[]
  if relRoles.any (fun s => g.rb.reflRoles.contains s) then
    for k in targets do
      if !reach.contains k then
        reach := reach.insert k
        queue := queue.push k
  for k in targets do
    let kIn := g.projIn.getD k {}
    if kIn.size ≤ relRoles.size then
      for (s, hs) in kIn.toList do
        if relSet.contains s then
          for h in hs do
            if !reach.contains h then
              reach := reach.insert h
              queue := queue.push h
    else
      for s in relRoles do
        for h in kIn.getD s #[] do
          if !reach.contains h then
            reach := reach.insert h
            queue := queue.push h
  let mut head : Nat := 0
  while head < queue.size do
    let k := queue[head]!
    head := head + 1
    let kIn := g.projIn.getD k {}
    if kIn.size ≤ relRoles.size then
      for (s, hs) in kIn.toList do
        if relSet.contains s then
          for h in hs do
            if !reach.contains h then
              reach := reach.insert h
              queue := queue.push h
    else
      for s in relRoles do
        for h in kIn.getD s #[] do
          if !reach.contains h then
            reach := reach.insert h
            queue := queue.push h
  return reach

/-- Fast 1-set backward reachability closure checker for transitive `r` (adaptive `kIn.size ≤ relRoles.size`). -/
def checkReachClosedTrans (g : UnravelGraph) (r : ObjectProperty)
    (targets : Array Nat) (reach : Std.HashSet Nat) : Bool :=
  let relRoles := (g.rb.subs.getD r #[]).push r
  let relSet : Std.HashSet ObjectProperty := relRoles.foldl (fun s x => s.insert x) {}
  let checkNode (k : Nat) : Bool :=
    let kIn := g.projIn.getD k {}
    if kIn.size ≤ relRoles.size then
      kIn.toList.all fun (s, hs) =>
        !relSet.contains s || hs.all fun h => reach.contains h
    else
      relRoles.all fun s =>
        (kIn.getD s #[]).all fun h => reach.contains h
  let baseOk := targets.all checkNode
  let stepOk := reach.toList.all checkNode
  let reflOk :=
    !(relRoles.any fun s0 => g.rb.reflRoles.contains s0) ||
    targets.all fun k => reach.contains k
  !g.rb.hasSup (.named topObjectProperty) r &&
  !g.rb.hasSup (.inverse topObjectProperty) r &&
  baseOk && stepOk && reflOk

private theorem mem_foldl_insert_op {xs : List ObjectProperty} {s0 : Std.HashSet ObjectProperty}
    {v : ObjectProperty} :
    v ∈ xs.foldl (fun s x => s.insert x) s0 ↔ v ∈ s0 ∨ v ∈ xs := by
  induction xs generalizing s0 with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((rfl | h) | h)
      · exact .inr (.inl rfl)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | rfl | h)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr h

/-- Soundness of `checkReachClosedTrans`: any `RBoxClosure o g.projBase s u v` with `s ⊑*_1 r`
    maps `v ∈ targets` or `v ∈ reach` to `u ∈ reach`. -/
theorem checkReachClosedTrans_sound {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) {r : ObjectProperty}
    {targets : Array Nat} {reach : Std.HashSet Nat}
    (hclosed : checkReachClosedTrans g r targets reach = true) :
    ∀ {s : ObjectProperty} {u v : Fin g.numNodes},
      RBoxClosure o g.projBase s u v →
      (g.rb.hasSup s r = true →
        (v.val ∈ targets.toList → reach.contains u.val = true) ∧
        (reach.contains v.val = true → reach.contains u.val = true)) ∧
      (g.rb.hasSup s.converse r = true →
        (u.val ∈ targets.toList → reach.contains v.val = true) ∧
        (reach.contains u.val = true → reach.contains v.val = true)) := by
  have hrb := checkUnravelConsistent_rb hc
  have haxAll : ∀ ax ∈ o,
      (match ax with
       | .subObjectProperty a b =>
         Profile.objPropIRI b != bottomObjectProperty && g.rb.hasSup a b && g.rb.hasSup a.converse b.converse
       | .equivalentObjectProperties rs =>
         rs.all fun a => Profile.objPropIRI a != bottomObjectProperty &&
           rs.all fun b => g.rb.hasSup a b && g.rb.hasSup a.converse b.converse
       | .inverseObjectProperties a b =>
         Profile.objPropIRI a != bottomObjectProperty && Profile.objPropIRI b != bottomObjectProperty &&
         g.rb.hasSup a b.converse && g.rb.hasSup a.converse b &&
         g.rb.hasSup b a.converse && g.rb.hasSup b.converse a
       | .symmetricObjectProperty a =>
         Profile.objPropIRI a != bottomObjectProperty && g.rb.hasSup a a.converse && g.rb.hasSup a.converse a
       | .transitiveObjectProperty a =>
         Profile.objPropIRI a != bottomObjectProperty && g.rb.transRoles.contains a && g.rb.transRoles.contains a.converse
       | .subObjectPropertyChain rs b =>
         Profile.objPropIRI b != bottomObjectProperty &&
         match rs with
         | [] => g.rb.reflRoles.contains b && g.rb.reflRoles.contains b.converse
         | [a] => g.rb.hasSup a b && g.rb.hasSup a.converse b.converse
         | _ => false
       | .reflexiveObjectProperty a =>
         Profile.objPropIRI a != bottomObjectProperty && g.rb.reflRoles.contains a && g.rb.reflRoles.contains a.converse
       | _ => true) = true := by
    unfold checkRBoxInfo at hrb
    simp only [Bool.and_eq_true] at hrb
    have := array_all_iff_u.mp hrb.2
    intro ax hax; exact this ax (by simpa using hax)
  unfold checkReachClosedTrans at hclosed
  dsimp only at hclosed
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hclosed
  obtain ⟨⟨⟨⟨htop1, htop2⟩, hbase⟩, hstep⟩, hrefl⟩ := hclosed
  let relRoles := (g.rb.subs.getD r #[]).push r
  let relSet : Std.HashSet ObjectProperty := relRoles.foldl (fun s x => s.insert x) {}
  have hrelMem : ∀ s, g.rb.hasSup s r = true → s ∈ relRoles.toList := by
    intro s hs
    rcases g.rb.subs_complete hrb hs with rfl | hsub
    · simp [relRoles]
    · simp [relRoles, hsub]
  have hrelSetMem : ∀ s, g.rb.hasSup s r = true → relSet.contains s = true := by
    intro s hs
    apply Std.HashSet.contains_iff_mem.mpr
    show s ∈ relRoles.foldl (fun (acc : Std.HashSet ObjectProperty) x => acc.insert x) {}
    rw [← Array.foldl_toList, mem_foldl_insert_op]
    exact .inr (hrelMem s hs)
  have hcheckNodeApply : ∀ {k : Nat} {s : ObjectProperty} {h : Nat},
      (let kIn := g.projIn.getD k {}
       if kIn.size ≤ relRoles.size then
         kIn.toList.all fun (s, hs) => !relSet.contains s || hs.all fun h => reach.contains h
       else
         relRoles.all fun s => (kIn.getD s #[]).all fun h => reach.contains h) = true →
      g.rb.hasSup s r = true →
      h ∈ ((g.projIn.getD k {}).getD s #[]).toList →
      reach.contains h = true := by
    intro k s h hcn hsr hmem
    dsimp only at hcn
    split at hcn
    · rw [Std.HashMap.getD_eq_getD_getElem?] at hmem
      cases hget : (g.projIn.getD k {})[s]? with
      | none => rw [hget] at hmem; simp at hmem
      | some hs =>
        rw [hget] at hmem
        have hkv : (s, hs) ∈ (g.projIn.getD k {}).toList :=
          Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget
        have hrow := List.all_eq_true.mp hcn (s, hs) hkv
        have hsrS := hrelSetMem s hsr
        simp only [Bool.or_eq_true, Bool.not_eq_true', hsrS, Bool.true_eq_false, false_or] at hrow
        exact array_all_iff_u.mp hrow h hmem
    · exact array_all_iff_u.mp (array_all_iff_u.mp hcn s (hrelMem s hsr)) h hmem
  intro s u v hrel
  induction hrel with
  | base hb =>
    rename_i s u v
    have hproj := checkUnravelConsistent_proj hc hb
    constructor
    · intro hsr
      exact ⟨fun hv => hcheckNodeApply (array_all_iff_u.mp hbase v.val hv) hsr hproj.2.1,
             fun hv => hcheckNodeApply (List.all_eq_true.mp hstep v.val (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hv))) hsr hproj.2.1⟩
    · intro hsr
      exact ⟨fun hu => hcheckNodeApply (array_all_iff_u.mp hbase u.val hu) hsr hproj.2.2.2,
             fun hu => hcheckNodeApply (List.all_eq_true.mp hstep u.val (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hu))) hsr hproj.2.2.2⟩
  | conv _ ih =>
    simpa [objectProperty_converse_converse] using And.intro ih.2 ih.1
  | top =>
    exact ⟨fun hs => (by rw [htop1] at hs; cases hs),
           fun hs => (by change g.rb.hasSup (.inverse topObjectProperty) r = true at hs; rw [htop2] at hs; cases hs)⟩
  | sub hax _ ih =>
    have h1 := haxAll _ hax; simp only [Bool.and_eq_true] at h1
    exact ⟨fun hsr => ih.1 (g.rb.hasSup_trans hrb h1.1.2 hsr),
           fun hsr => ih.2 (g.rb.hasSup_trans hrb h1.2 hsr)⟩
  | equiv hax h1 h2 _ ih =>
    have he := haxAll _ hax
    have he1 := List.all_eq_true.mp he _ h1; simp only [Bool.and_eq_true] at he1
    have he2 := List.all_eq_true.mp he1.2 _ h2; simp only [Bool.and_eq_true] at he2
    exact ⟨fun hsr => ih.1 (g.rb.hasSup_trans hrb he2.1 hsr),
           fun hsr => ih.2 (g.rb.hasSup_trans hrb he2.2 hsr)⟩
  | inv_lr hax _ ih =>
    have hi := haxAll _ hax; simp only [Bool.and_eq_true] at hi
    exact ⟨fun hsr => ih.2 (g.rb.hasSup_trans hrb hi.1.1.2 hsr),
           fun hsr => ih.1 (g.rb.hasSup_trans hrb hi.1.1.1.2 hsr)⟩
  | inv_rl hax _ ih =>
    have hi := haxAll _ hax; simp only [Bool.and_eq_true] at hi
    exact ⟨fun hsr => ih.2 (g.rb.hasSup_trans hrb hi.2 hsr),
           fun hsr => ih.1 (g.rb.hasSup_trans hrb hi.1.2 hsr)⟩
  | symm hax _ ih =>
    have hsy := haxAll _ hax; simp only [Bool.and_eq_true] at hsy
    exact ⟨fun hsr => ih.2 (g.rb.hasSup_trans hrb hsy.2 hsr),
           fun hsr => ih.1 (g.rb.hasSup_trans hrb hsy.1.2 hsr)⟩
  | trans _ _ _ ih1 ih2 =>
    exact ⟨fun hsr => ⟨fun hz => (ih1.1 hsr).2 ((ih2.1 hsr).1 hz),
                       fun hz => (ih1.1 hsr).2 ((ih2.1 hsr).2 hz)⟩,
           fun hsr => ⟨fun hx => (ih2.2 hsr).2 ((ih1.2 hsr).1 hx),
                       fun hx => (ih2.2 hsr).2 ((ih1.2 hsr).2 hx)⟩⟩
  | chain1 hax _ ih =>
    have hc1 := haxAll _ hax; simp only [Bool.and_eq_true] at hc1
    exact ⟨fun hsr => ih.1 (g.rb.hasSup_trans hrb hc1.2.1 hsr),
           fun hsr => ih.2 (g.rb.hasSup_trans hrb hc1.2.2 hsr)⟩
  | chain0 hax =>
    rename_i s0 x
    have hax0 := haxAll _ hax; simp only [Bool.and_eq_true] at hax0
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hrefl
    constructor
    · intro hsr
      refine ⟨fun hx => ?_, fun hx => hx⟩
      rcases hrefl with hno | hall
      · have : relRoles.any (fun s => g.rb.reflRoles.contains s) = true :=
          array_any_iff_u.mpr ⟨s0, hrelMem s0 hsr, hax0.2.1⟩
        rw [this] at hno; cases hno
      · exact array_all_iff_u.mp hall x.val hx
    · intro hsr
      refine ⟨fun hx => ?_, fun hx => hx⟩
      rcases hrefl with hno | hall
      · have : relRoles.any (fun s => g.rb.reflRoles.contains s) = true :=
          array_any_iff_u.mpr ⟨s0.converse, hrelMem s0.converse hsr, hax0.2.2⟩
        rw [this] at hno; cases hno
      · exact array_all_iff_u.mp hall x.val hx
  | refl hax =>
    rename_i s0 x
    have hax0 := haxAll _ hax; simp only [Bool.and_eq_true] at hax0
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hrefl
    constructor
    · intro hsr
      refine ⟨fun hx => ?_, fun hx => hx⟩
      rcases hrefl with hno | hall
      · have : relRoles.any (fun s => g.rb.reflRoles.contains s) = true :=
          array_any_iff_u.mpr ⟨s0, hrelMem s0 hsr, hax0.1.2⟩
        rw [this] at hno; cases hno
      · exact array_all_iff_u.mp hall x.val hx
    · intro hsr
      refine ⟨fun hx => ?_, fun hx => hx⟩
      rcases hrefl with hno | hall
      · have : relRoles.any (fun s => g.rb.reflRoles.contains s) = true :=
          array_any_iff_u.mpr ⟨s0.converse, hrelMem s0.converse hsr, hax0.2⟩
        rw [this] at hno; cases hno
      · exact array_all_iff_u.mp hall x.val hx

/-- Compute backward reachability sets `reach[s]` for all roles `s` feeding `r` from `targets`,
    returning a map `s ↦ HashSet Nat` whose closure is independently verified by `checkReachClosed`. -/
def computeBackwardReach (g : UnravelGraph) (r : ObjectProperty)
    (targets : Array Nat) : Std.HashMap ObjectProperty (Std.HashSet Nat) := Id.run do
  -- Collect all roles `s` that can reach `r` via `hasSup`
  let mut relRoles : Array ObjectProperty := #[r]
  let mut relSet : Std.HashSet ObjectProperty := ({} : Std.HashSet ObjectProperty).insert r
  for s in g.rb.subs.getD r #[] do
    if !relSet.contains s then
      relSet := relSet.insert s
      relRoles := relRoles.push s
  -- Initialize from `targets` (plus reflexive roles if any)
  let mut reach : Std.HashMap ObjectProperty (Std.HashSet Nat) := {}
  let mut queue : Array (ObjectProperty × Nat) := #[]
  let mut inQ : Std.HashSet (ObjectProperty × Nat) := {}
  let pushPair := fun (s : ObjectProperty) (h : Nat)
      (reach : Std.HashMap ObjectProperty (Std.HashSet Nat))
      (queue : Array (ObjectProperty × Nat))
      (inQ : Std.HashSet (ObjectProperty × Nat)) =>
    if inQ.contains (s, h) then (reach, queue, inQ)
    else
      (reach.alter s (fun o => some ((o.getD {}).insert h)),
       queue.push (s, h),
       inQ.insert (s, h))
  -- Reflexive roles in `g.rb.reflRoles`
  for s in relRoles do
    if g.rb.reflRoles.contains s then
      for sr in (g.rb.sups.getD s #[]).push s do
        if relSet.contains sr then
          for k in targets do
            (reach, queue, inQ) := pushPair sr k reach queue inQ
  -- 1-step backward edges from `targets`
  for k in targets do
    let kIn := g.projIn.getD k {}
    for s in relRoles do
      for h in kIn.getD s #[] do
        for sr in (g.rb.sups.getD s #[]).push s do
          if relSet.contains sr then
            (reach, queue, inQ) := pushPair sr h reach queue inQ
  -- Transitive closure along `relRoles` that are in `g.rb.transRoles`
  let mut head : Nat := 0
  while head < queue.size do
    let (s, k) := queue[head]!
    head := head + 1
    if g.rb.transRoles.contains s then
      let kIn := g.projIn.getD k {}
      for s0 in (g.rb.subs.getD s #[]).push s do
        for h in kIn.getD s0 #[] do
          for sr in (g.rb.sups.getD s #[]).push s do
            if relSet.contains sr then
              (reach, queue, inQ) := pushPair sr h reach queue inQ
  return reach

/-- Check that `reach` is a sound backward reachability over-approximation for `(r, targets)`
    under `RBoxClosure o g.projBase`:
    1. Every `k ∈ targets` propagates backward along 1-step `projIn[k]` for every `s ⊑*_1 r`.
    2. For every transitive `t ∈ transRoles` with `t ⊑*_1 r`, every `k ∈ reach[t]` propagates
       backward along `projIn[k]` for every `s0 ⊑*_1 t` into `reach[t]`.
    3. Monotonicity: for every `s1 ⊑*_1 s2 ⊑*_1 r`, `reach[s1] ⊆ reach[s2]`.
    4. Reflexive/empty-chain roles in `g.rb.reflRoles` feeding `r` contain `targets`. -/
def checkReachClosed (g : UnravelGraph) (r : ObjectProperty)
    (targets : Array Nat) (reach : Std.HashMap ObjectProperty (Std.HashSet Nat)) : Bool :=
  let relRoles := (g.rb.subs.getD r #[]).push r
  let hasIn (s : ObjectProperty) (h : Nat) : Bool := (reach.getD s {}).contains h
  -- (1) Base 1-step backward from `targets`
  let baseOk := targets.all fun k =>
    let kIn := g.projIn.getD k {}
    relRoles.all fun s =>
      (kIn.getD s #[]).all fun h => hasIn s h
  -- (2) Transitive step backward from `reach[t]` for every transitive `t ⊑*_1 r`
  let transOk := relRoles.all fun t =>
    if !g.rb.transRoles.contains t then true
    else
      (reach.getD t {}).toList.all fun k =>
        let kIn := g.projIn.getD k {}
        ((g.rb.subs.getD t #[]).push t).all fun s0 =>
          (kIn.getD s0 #[]).all fun h => hasIn t h
  -- (3) Role-subsumption monotonicity within `relRoles`
  let monoOk := relRoles.all fun s1 =>
    let r1 := (reach.getD s1 {}).toList
    ((g.rb.sups.getD s1 #[]).push s1).all fun s2 =>
      !g.rb.hasSup s2 r || r1.all fun h => hasIn s2 h
  -- (4) Reflexive / 0-ary chain roles feeding `r`
  let reflOk := relRoles.all fun s0 =>
    !g.rb.reflRoles.contains s0 || targets.all fun k => hasIn s0 k
  !g.rb.hasSup (.named topObjectProperty) r &&
  !g.rb.hasSup (.inverse topObjectProperty) r &&
  baseOk && transOk && monoOk && reflOk

/-- Soundness of `checkReachClosed`: any `RBoxClosure o g.projBase s u v` with `s ⊑*_1 r`
    and `v ∈ targets` implies `u ∈ reach[s]`, and for any transitive `t` with `s ⊑*_1 t ⊑*_1 r`,
    `v ∈ reach[t] → u ∈ reach[t]`. -/
theorem checkReachClosed_sound {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) {r : ObjectProperty}
    {targets : Array Nat} {reach : Std.HashMap ObjectProperty (Std.HashSet Nat)}
    (hclosed : checkReachClosed g r targets reach = true) :
    ∀ {s : ObjectProperty} {u v : Fin g.numNodes},
      RBoxClosure o g.projBase s u v →
      (g.rb.hasSup s r = true →
        (v.val ∈ targets.toList → (reach.getD s {}).contains u.val = true) ∧
        (∀ t, g.rb.hasSup s t = true → g.rb.hasSup t r = true → g.rb.transRoles.contains t = true →
          (reach.getD t {}).contains v.val = true → (reach.getD t {}).contains u.val = true)) ∧
      (g.rb.hasSup s.converse r = true →
        (u.val ∈ targets.toList → (reach.getD s.converse {}).contains v.val = true) ∧
        (∀ t, g.rb.hasSup s.converse t = true → g.rb.hasSup t r = true → g.rb.transRoles.contains t = true →
          (reach.getD t {}).contains u.val = true → (reach.getD t {}).contains v.val = true)) := by
  have hrb := checkUnravelConsistent_rb hc
  have haxAll : ∀ ax ∈ o,
      (match ax with
       | .subObjectProperty a b =>
         Profile.objPropIRI b != bottomObjectProperty && g.rb.hasSup a b && g.rb.hasSup a.converse b.converse
       | .equivalentObjectProperties rs =>
         rs.all fun a => Profile.objPropIRI a != bottomObjectProperty &&
           rs.all fun b => g.rb.hasSup a b && g.rb.hasSup a.converse b.converse
       | .inverseObjectProperties a b =>
         Profile.objPropIRI a != bottomObjectProperty && Profile.objPropIRI b != bottomObjectProperty &&
         g.rb.hasSup a b.converse && g.rb.hasSup a.converse b &&
         g.rb.hasSup b a.converse && g.rb.hasSup b.converse a
       | .symmetricObjectProperty a =>
         Profile.objPropIRI a != bottomObjectProperty && g.rb.hasSup a a.converse && g.rb.hasSup a.converse a
       | .transitiveObjectProperty a =>
         Profile.objPropIRI a != bottomObjectProperty && g.rb.transRoles.contains a && g.rb.transRoles.contains a.converse
       | .subObjectPropertyChain rs b =>
         Profile.objPropIRI b != bottomObjectProperty &&
         match rs with
         | [] => g.rb.reflRoles.contains b && g.rb.reflRoles.contains b.converse
         | [a] => g.rb.hasSup a b && g.rb.hasSup a.converse b.converse
         | _ => false
       | .reflexiveObjectProperty a =>
         Profile.objPropIRI a != bottomObjectProperty && g.rb.reflRoles.contains a && g.rb.reflRoles.contains a.converse
       | _ => true) = true := by
    unfold checkRBoxInfo at hrb
    simp only [Bool.and_eq_true] at hrb
    have := array_all_iff_u.mp hrb.2
    intro ax hax; exact this ax (by simpa using hax)
  unfold checkReachClosed at hclosed
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hclosed
  obtain ⟨⟨⟨⟨⟨htop1, htop2⟩, hbase⟩, htrans⟩, hmono⟩, hrefl⟩ := hclosed
  have hrelMem : ∀ s, g.rb.hasSup s r = true → s ∈ ((g.rb.subs.getD r #[]).push r).toList := by
    intro s hs
    rcases g.rb.subs_complete hrb hs with rfl | hsub
    · simp
    · simp [hsub]
  have hsubMem : ∀ s t, g.rb.hasSup s t = true → s ∈ ((g.rb.subs.getD t #[]).push t).toList := by
    intro s t hs
    rcases g.rb.subs_complete hrb hs with rfl | hsub
    · simp
    · simp [hsub]
  have hmonoApply : ∀ {s1 s2 h}, g.rb.hasSup s1 s2 = true → g.rb.hasSup s2 r = true →
      (reach.getD s1 {}).contains h = true → (reach.getD s2 {}).contains h = true := by
    intro s1 s2 h h12 h2r hm1
    have h1r := g.rb.hasSup_trans hrb h12 h2r
    have hs1Ok := array_all_iff_u.mp hmono s1 (hrelMem s1 h1r)
    have hs2In : s2 ∈ ((g.rb.sups.getD s1 #[]).push s1).toList := by
      unfold RBoxInfo.hasSup at h12
      rcases Bool.or_eq_true _ _ |>.mp h12 with heq | hmem
      · have := beq_iff_eq.mp heq; subst this; simp
      · simp [array_contains_iff_u.mp hmem]
    have hs2Ok := array_all_iff_u.mp hs1Ok s2 hs2In
    simp only [Bool.or_eq_true, Bool.not_eq_true', h2r, Bool.true_eq_false, false_or] at hs2Ok
    exact List.all_eq_true.mp hs2Ok h (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hm1))
  intro s u v hrel
  induction hrel with
  | base hb =>
    rename_i s u v
    have hproj := checkUnravelConsistent_proj hc hb
    constructor
    · intro hsr
      refine ⟨fun hv => ?_, fun t hst htr httr hvt => ?_⟩
      · have hkOk := array_all_iff_u.mp hbase v.val hv
        have hsOk := array_all_iff_u.mp hkOk s (hrelMem s hsr)
        exact array_all_iff_u.mp hsOk u.val hproj.2.1
      · have htOk := array_all_iff_u.mp htrans t (hrelMem t htr)
        simp only [httr] at htOk
        have hkOk := List.all_eq_true.mp htOk v.val (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvt))
        have hsOk := array_all_iff_u.mp hkOk s (hsubMem s t hst)
        exact array_all_iff_u.mp hsOk u.val hproj.2.1
    · intro hsr
      refine ⟨fun hu => ?_, fun t hst htr httr hut => ?_⟩
      · have hkOk := array_all_iff_u.mp hbase u.val hu
        have hsOk := array_all_iff_u.mp hkOk s.converse (hrelMem s.converse hsr)
        exact array_all_iff_u.mp hsOk v.val hproj.2.2.2
      · have htOk := array_all_iff_u.mp htrans t (hrelMem t htr)
        simp only [httr] at htOk
        have hkOk := List.all_eq_true.mp htOk u.val (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hut))
        have hsOk := array_all_iff_u.mp hkOk s.converse (hsubMem s.converse t hst)
        exact array_all_iff_u.mp hsOk v.val hproj.2.2.2
  | conv _ ih =>
    simpa [objectProperty_converse_converse] using And.intro ih.2 ih.1
  | top =>
    exact ⟨fun hs => (by rw [htop1] at hs; cases hs),
           fun hs => (by change g.rb.hasSup (.inverse topObjectProperty) r = true at hs; rw [htop2] at hs; cases hs)⟩
  | sub hax _ ih =>
    have h1 := haxAll _ hax
    simp only [Bool.and_eq_true] at h1
    constructor
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb h1.1.2 hsr
      exact ⟨fun hv => hmonoApply h1.1.2 hsr ((ih.1 h1r).1 hv),
             fun t hst htr httr hvt => (ih.1 h1r).2 t (g.rb.hasSup_trans hrb h1.1.2 hst) htr httr hvt⟩
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb h1.2 hsr
      exact ⟨fun hu => hmonoApply h1.2 hsr ((ih.2 h1r).1 hu),
             fun t hst htr httr hut => (ih.2 h1r).2 t (g.rb.hasSup_trans hrb h1.2 hst) htr httr hut⟩
  | equiv hax h1 h2 _ ih =>
    have he := haxAll _ hax
    have he1 := List.all_eq_true.mp he _ h1
    simp only [Bool.and_eq_true] at he1
    have he2 := List.all_eq_true.mp he1.2 _ h2
    simp only [Bool.and_eq_true] at he2
    constructor
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb he2.1 hsr
      exact ⟨fun hv => hmonoApply he2.1 hsr ((ih.1 h1r).1 hv),
             fun t hst htr httr hvt => (ih.1 h1r).2 t (g.rb.hasSup_trans hrb he2.1 hst) htr httr hvt⟩
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb he2.2 hsr
      exact ⟨fun hu => hmonoApply he2.2 hsr ((ih.2 h1r).1 hu),
             fun t hst htr httr hut => (ih.2 h1r).2 t (g.rb.hasSup_trans hrb he2.2 hst) htr httr hut⟩
  | inv_lr hax _ ih =>
    have hi := haxAll _ hax
    simp only [Bool.and_eq_true] at hi
    constructor
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hi.1.1.2 hsr
      exact ⟨fun hv => hmonoApply hi.1.1.2 hsr ((ih.2 h1r).1 hv),
             fun t hst htr httr hvt => (ih.2 h1r).2 t (g.rb.hasSup_trans hrb hi.1.1.2 hst) htr httr hvt⟩
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hi.1.1.1.2 hsr
      exact ⟨fun hu => hmonoApply hi.1.1.1.2 hsr ((ih.1 h1r).1 hu),
             fun t hst htr httr hut => (ih.1 h1r).2 t (g.rb.hasSup_trans hrb hi.1.1.1.2 hst) htr httr hut⟩
  | inv_rl hax _ ih =>
    have hi := haxAll _ hax
    simp only [Bool.and_eq_true] at hi
    constructor
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hi.2 hsr
      exact ⟨fun hv => hmonoApply hi.2 hsr ((ih.2 h1r).1 hv),
             fun t hst htr httr hvt => (ih.2 h1r).2 t (g.rb.hasSup_trans hrb hi.2 hst) htr httr hvt⟩
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hi.1.2 hsr
      exact ⟨fun hu => hmonoApply hi.1.2 hsr ((ih.1 h1r).1 hu),
             fun t hst htr httr hut => (ih.1 h1r).2 t (g.rb.hasSup_trans hrb hi.1.2 hst) htr httr hut⟩
  | symm hax _ ih =>
    have hsy := haxAll _ hax
    simp only [Bool.and_eq_true] at hsy
    constructor
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hsy.2 hsr
      exact ⟨fun hv => hmonoApply hsy.2 hsr ((ih.2 h1r).1 hv),
             fun t hst htr httr hvt => (ih.2 h1r).2 t (g.rb.hasSup_trans hrb hsy.2 hst) htr httr hvt⟩
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hsy.1.2 hsr
      exact ⟨fun hu => hmonoApply hsy.1.2 hsr ((ih.1 h1r).1 hu),
             fun t hst htr httr hut => (ih.1 h1r).2 t (g.rb.hasSup_trans hrb hsy.1.2 hst) htr httr hut⟩
  | @trans s0 x y z hax _ _ ih1 ih2 =>
    have htrAx := haxAll _ hax
    simp only [Bool.and_eq_true] at htrAx
    constructor
    · intro hsr
      refine ⟨fun hz => ?_, fun t hst htr httr hzt => ?_⟩
      · have hy := (ih2.1 hsr).1 hz
        exact (ih1.1 hsr).2 s0 (g.rb.hasSup_refl s0) hsr htrAx.1.2 hy
      · have hy := (ih2.1 hsr).2 t hst htr httr hzt
        exact (ih1.1 hsr).2 t hst htr httr hy
    · intro hsr
      refine ⟨fun hx => ?_, fun t hst htr httr hxt => ?_⟩
      · have hy := (ih1.2 hsr).1 hx
        exact (ih2.2 hsr).2 s0.converse (g.rb.hasSup_refl s0.converse) hsr htrAx.2 hy
      · have hy := (ih1.2 hsr).2 t hst htr httr hxt
        exact (ih2.2 hsr).2 t hst htr httr hy
  | chain1 hax _ ih =>
    have hc1 := haxAll _ hax
    simp only [Bool.and_eq_true] at hc1
    constructor
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hc1.2.1 hsr
      exact ⟨fun hv => hmonoApply hc1.2.1 hsr ((ih.1 h1r).1 hv),
             fun t hst htr httr hvt => (ih.1 h1r).2 t (g.rb.hasSup_trans hrb hc1.2.1 hst) htr httr hvt⟩
    · intro hsr
      have h1r := g.rb.hasSup_trans hrb hc1.2.2 hsr
      exact ⟨fun hu => hmonoApply hc1.2.2 hsr ((ih.2 h1r).1 hu),
             fun t hst htr httr hut => (ih.2 h1r).2 t (g.rb.hasSup_trans hrb hc1.2.2 hst) htr httr hut⟩
  | chain0 hax =>
    rename_i s0 x
    have hax0 := haxAll _ hax
    simp only [Bool.and_eq_true] at hax0
    constructor
    · intro hsr
      refine ⟨fun hx => ?_, fun t hst htr httr hxt => hxt⟩
      have hrf := array_all_iff_u.mp hrefl s0 (hrelMem s0 hsr)
      simp only [Bool.or_eq_true, Bool.not_eq_true', hax0.2.1, Bool.true_eq_false, false_or] at hrf
      exact array_all_iff_u.mp hrf x.val hx
    · intro hsr
      refine ⟨fun hx => ?_, fun t hst htr httr hxt => hxt⟩
      have hrf := array_all_iff_u.mp hrefl s0.converse (hrelMem s0.converse hsr)
      simp only [Bool.or_eq_true, Bool.not_eq_true', hax0.2.2, Bool.true_eq_false, false_or] at hrf
      exact array_all_iff_u.mp hrf x.val hx
  | refl hax =>
    rename_i s0 x
    have hax0 := haxAll _ hax
    simp only [Bool.and_eq_true] at hax0
    constructor
    · intro hsr
      refine ⟨fun hx => ?_, fun t hst htr httr hxt => hxt⟩
      have hrf := array_all_iff_u.mp hrefl s0 (hrelMem s0 hsr)
      simp only [Bool.or_eq_true, Bool.not_eq_true', hax0.1.2, Bool.true_eq_false, false_or] at hrf
      exact array_all_iff_u.mp hrf x.val hx
    · intro hsr
      refine ⟨fun hx => ?_, fun t hst htr httr hxt => hxt⟩
      have hrf := array_all_iff_u.mp hrefl s0.converse (hrelMem s0.converse hsr)
      simp only [Bool.or_eq_true, Bool.not_eq_true', hax0.2, Bool.true_eq_false, false_or] at hrf
      exact array_all_iff_u.mp hrf x.val hx

/-! ### 7. Sound `mayHoldSet` / `mustHold` Abstract Evaluator & Axiom Checker -/

/-- Intersect two node arrays using a `HashSet` in $O(|xa| + |xb|)$. -/
private def intersectNodeArrays (xa xb : Array Nat) : Array Nat :=
  let (small, big) := if xa.size ≤ xb.size then (xa, xb) else (xb, xa)
  let bigSet : Std.HashSet Nat := big.foldl (fun s x => s.insert x) {}
  small.filter fun x => bigSet.contains x

private theorem mem_foldl_insert_nat {xs : List Nat} {s0 : Std.HashSet Nat} {v : Nat} :
    v ∈ xs.foldl (fun s x => s.insert x) s0 ↔ v ∈ s0 ∨ v ∈ xs := by
  induction xs generalizing s0 with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((rfl | h) | h)
      · exact .inr (.inl rfl)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | rfl | h)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr h

private theorem intersectNodeArrays_mem {xa xb : Array Nat} {v : Nat}
    (ha : v ∈ xa.toList) (hb : v ∈ xb.toList) :
    v ∈ (intersectNodeArrays xa xb).toList := by
  unfold intersectNodeArrays
  dsimp only
  split
  · rw [Array.toList_filter, List.mem_filter]
    refine ⟨ha, Std.HashSet.contains_iff_mem.mpr ?_⟩
    rw [← Array.foldl_toList, mem_foldl_insert_nat]
    exact .inr hb
  · rw [Array.toList_filter, List.mem_filter]
    refine ⟨hb, Std.HashSet.contains_iff_mem.mpr ?_⟩
    rw [← Array.foldl_toList, mem_foldl_insert_nat]
    exact .inr ha

/-- Collect 1-step predecessors of `targets` along all 1-step subroles of `r` in `projIn`. -/
private def simplePredecessors (g : UnravelGraph) (r : ObjectProperty) (targets : Array Nat) :
    Array Nat :=
  let subs := (g.rb.subs.getD r #[]).push r
  let acc : Std.HashSet Nat :=
    targets.foldl (fun s k =>
      let kIn := g.projIn.getD k {}
      subs.foldl (fun s r0 =>
        (kIn.getD r0 #[]).foldl (fun s h => s.insert h) s) s) {}
  acc.toList.toArray

private theorem simplePredecessors_mem {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) {r r0 : ObjectProperty}
    {targets : Array Nat} {u v : Fin g.numNodes}
    (hsup : g.rb.hasSup r0 r = true)
    (hproj : u.val ∈ ((g.projIn.getD v.val {}).getD r0 #[]).toList)
    (hv : v.val ∈ targets.toList) :
    u.val ∈ (simplePredecessors g r targets).toList := by
  have hrb := checkUnravelConsistent_rb hc
  unfold simplePredecessors
  have hmemSet : u.val ∈ targets.foldl (fun s k =>
      let kIn := g.projIn.getD k {}
      ((g.rb.subs.getD r #[]).push r).foldl (fun s r0 =>
        (kIn.getD r0 #[]).foldl (fun s h => s.insert h) s) s) ({} : Std.HashSet Nat) := by
    have hfold : ∀ (ts : List Nat) (s0 : Std.HashSet Nat),
        (u.val ∈ s0 ∨ v.val ∈ ts) →
        u.val ∈ ts.foldl (fun s k =>
          let kIn := g.projIn.getD k {}
          ((g.rb.subs.getD r #[]).push r).foldl (fun s r0 =>
            (kIn.getD r0 #[]).foldl (fun s h => s.insert h) s) s) s0 := by
      intro ts
      induction ts with
      | nil => intro s0 h; rcases h with h | h; exact h; cases h
      | cons k rest ih =>
        intro s0 h
        rw [List.foldl_cons]
        apply ih
        rcases h with h0 | hmem
        · left
          have hmono : ∀ (rs : List ObjectProperty) (s : Std.HashSet Nat), u.val ∈ s →
              u.val ∈ rs.foldl (fun s r0 => ((g.projIn.getD k {}).getD r0 #[]).foldl (fun s h => s.insert h) s) s := by
            intro rs
            induction rs with
            | nil => intro s hs; exact hs
            | cons r1 rtl ihr =>
              intro s hs; rw [List.foldl_cons]; apply ihr
              rw [← Array.foldl_toList, mem_foldl_insert_nat]; exact .inl hs
          rw [← Array.foldl_toList]
          exact hmono _ s0 h0
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · left
            have hr0In : r0 ∈ ((g.rb.subs.getD r #[]).push r).toList := by
              rcases g.rb.subs_complete hrb hsup with rfl | hsub
              · simp
              · simp [hsub]
            have hstep : ∀ (rs : List ObjectProperty) (s : Std.HashSet Nat),
                (u.val ∈ s ∨ r0 ∈ rs) →
                u.val ∈ rs.foldl (fun s r1 => ((g.projIn.getD v.val {}).getD r1 #[]).foldl (fun s h => s.insert h) s) s := by
              intro rs
              induction rs with
              | nil => intro s hs; rcases hs with h | h; exact h; cases h
              | cons r1 rtl ihr =>
                intro s hs; rw [List.foldl_cons]; apply ihr
                rcases hs with h | hrm
                · left; rw [← Array.foldl_toList, mem_foldl_insert_nat]; exact .inl h
                · rcases List.mem_cons.mp hrm with rfl | hrtl
                  · left; rw [← Array.foldl_toList, mem_foldl_insert_nat]; exact .inr hproj
                  · exact .inr hrtl
            rw [← Array.foldl_toList]
            exact hstep _ s0 (.inr hr0In)
          · exact .inr hrest
    rw [← Array.foldl_toList]
    exact hfold targets.toList {} (.inr hv)
  have htoList : u.val ∈ (targets.foldl (fun s k =>
      let kIn := g.projIn.getD k {}
      ((g.rb.subs.getD r #[]).push r).foldl (fun s r0 =>
        (kIn.getD r0 #[]).foldl (fun s h => s.insert h) s) s) ({} : Std.HashSet Nat)).toList :=
    Std.HashSet.mem_toList.mpr hmemSet
  simpa using htoList

/-- Sound over-approximation of `{h < g.numNodes | ∃ x, x.tip = h ∧ classHolds I x e}`.
    `none` means "all nodes `0 .. g.numNodes - 1`". -/
def mayHoldSet (o : Ontology) (g : UnravelGraph) : ClassExpr → Option (Array Nat)
  | .named c =>
    if c == thing then none
    else if c == nothing then some #[]
    else some (g.clsNodes.getD c #[])
  | .intersection a b =>
    match mayHoldSet o g a, mayHoldSet o g b with
    | some xa, some xb => some (intersectNodeArrays xa xb)
    | some xa, none => some xa
    | none, some xb => some xb
    | none, none => none
  | .union a b =>
    match mayHoldSet o g a, mayHoldSet o g b with
    | some xa, some xb => some (xa ++ xb)
    | _, _ => none
  | .objectSome r f | .objectMin (_ + 1) r f | .objectExact (_ + 1) r f =>
    if Profile.objPropIRI r == bottomObjectProperty then some #[]
    else if Profile.objPropIRI r == topObjectProperty then
      match mayHoldSet o g f with
      | some ys => if ys.isEmpty then some #[] else none
      | none => none
    else
      match mayHoldSet o g f with
      | none => none
      | some targets =>
        if targets.isEmpty then some #[]
        else if isSimpleRole g.rb r then
          some (simplePredecessors g r targets)
        else if g.rb.transRoles.contains r then
          let reach := computeBackwardReachTrans g r targets
          if checkReachClosedTrans g r targets reach then
            some reach.toList.toArray
          else none
        else
          let reach := computeBackwardReach g r targets
          if checkReachClosed g r targets reach then
            some (reach.getD r {}).toList.toArray
          else none
  | _ => none

private theorem mayHoldSet_exist_complete {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes)
    (r : ObjectProperty) (f : ClassExpr) {xs : Array Nat}
    (ihf : ∀ {ys : Array Nat}, mayHoldSet o g f = some ys →
      ∀ (y : UnravelNode g), classHolds (g.toInterpretation o dm hne) y f → y.tip.val ∈ ys.toList)
    (h : (if Profile.objPropIRI r == bottomObjectProperty then some #[]
      else if Profile.objPropIRI r == topObjectProperty then
        match mayHoldSet o g f with
        | some ys => if ys.isEmpty then some #[] else none
        | none => none
      else
        match mayHoldSet o g f with
        | none => none
        | some targets =>
          if targets.isEmpty then some #[]
          else if isSimpleRole g.rb r then
            some (simplePredecessors g r targets)
          else if g.rb.transRoles.contains r then
            let reach := computeBackwardReachTrans g r targets
            if checkReachClosedTrans g r targets reach then
              some reach.toList.toArray
            else none
          else
            let reach := computeBackwardReach g r targets
            if checkReachClosed g r targets reach then
              some (reach.getD r {}).toList.toArray
            else none) = some xs)
    (x y : UnravelNode g) (hxy : objectHolds (g.toInterpretation o dm hne) r x y)
    (hyf : classHolds (g.toInterpretation o dm hne) y f) :
    x.tip.val ∈ xs.toList := by
  have hrb := checkUnravelConsistent_rb hc
  have hnoBot := checkUnravelConsistent_noBot hc
  have hrel : RBoxClosure o g.baseEdge r x y := (objectHolds_unravel_iff hne hnoBot r x y).mp hxy
  split at h
  · rename_i hbot
    exact absurd (beq_iff_eq.mp hbot) (hnoBot r x y hrel)
  · split at h
    · cases hf : mayHoldSet o g f with
      | none => simp [hf] at h
      | some ys =>
        simp only [hf] at h
        have hym := ihf hf y hyf
        split at h
        · rename_i hemp
          have hnil : ys.toList = [] := by
            revert hemp; cases ys with | mk l => intro hemp; cases l with | nil => rfl | cons _ _ => simp [Array.isEmpty] at hemp
          rw [hnil] at hym; cases hym
        · cases h
    · cases hf : mayHoldSet o g f with
      | none => simp [hf] at h
      | some targets =>
        simp only [hf] at h
        have hym := ihf hf y hyf
        split at h
        · rename_i hemp
          have hnil : targets.toList = [] := by
            revert hemp; cases targets with | mk l => intro hemp; cases l with | nil => rfl | cons _ _ => simp [Array.isEmpty] at hemp
          rw [hnil] at hym; cases hym
        · split at h
          · rename_i hsimp
            cases h
            obtain ⟨r0, hr0Sup, hdir⟩ := (rboxClosure_simple hrb hsimp hrel).1 (g.rb.hasSup_refl r)
            rcases hdir with hfwd | hbwd
            · have hp := checkUnravelConsistent_proj hc (tip_baseEdge hfwd)
              exact simplePredecessors_mem hc hr0Sup hp.2.1 hym
            · have hp := checkUnravelConsistent_proj hc (tip_baseEdge hbwd)
              have hinv : x.tip.val ∈ ((g.projIn.getD y.tip.val {}).getD r0 #[]).toList := by
                simpa [objectProperty_converse_converse] using hp.2.2.2
              exact simplePredecessors_mem hc hr0Sup hinv hym
          · split at h
            · split at h
              · rename_i hclosed
                cases h
                have hprojRel : RBoxClosure o g.projBase r x.tip y.tip :=
                  rboxClosure_map UnravelNode.tip (fun _ _ _ hb => tip_baseEdge hb) hrel
                have hin := ((checkReachClosedTrans_sound hc hclosed hprojRel).1 (g.rb.hasSup_refl r)).1 hym
                exact List.toList_toArray ▸ Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hin)
              · cases h
            · split at h
              · rename_i hclosed
                cases h
                have hprojRel : RBoxClosure o g.projBase r x.tip y.tip :=
                  rboxClosure_map UnravelNode.tip (fun _ _ _ hb => tip_baseEdge hb) hrel
                have hin := ((checkReachClosed_sound hc hclosed hprojRel).1 (g.rb.hasSup_refl r)).1 hym
                exact List.toList_toArray ▸ Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hin)
              · cases h

theorem mayHoldSet_complete {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes) :
    ∀ (e : ClassExpr) {xs : Array Nat},
      mayHoldSet o g e = some xs →
      ∀ (x : UnravelNode g), classHolds (g.toInterpretation o dm hne) x e →
      x.tip.val ∈ xs.toList
  | .named c, xs, h, x, hx => by
    unfold mayHoldSet at h
    by_cases ht : c = thing
    · subst ht; simp at h
    · by_cases hn : c = nothing
      · subst hn; exact ((g.toInterpretation o dm hne).nothingExt x hx).elim
      · have hnt : (c == thing) = false := beq_false_of_ne ht
        have hnn : (c == nothing) = false := beq_false_of_ne hn
        simp only [hnt, hnn, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hct : (g.nodeClasses.getD x.tip.val {}).contains c = true := by
          simpa [classHolds, UnravelGraph.toInterpretation, UnravelGraph.hasCls, hnt, hnn] using hx
        exact checkUnravelConsistent_cls_mem hc x.tip.isLt hct ht hn
  | .intersection a b, xs, h, x, ⟨hxa, hxb⟩ => by
    unfold mayHoldSet at h
    cases ha : mayHoldSet o g a <;> cases hb : mayHoldSet o g b <;> simp only [ha, hb] at h
    · cases h
    · cases h; exact mayHoldSet_complete hc hne b hb x hxb
    · cases h; exact mayHoldSet_complete hc hne a ha x hxa
    · cases h
      exact intersectNodeArrays_mem (mayHoldSet_complete hc hne a ha x hxa)
        (mayHoldSet_complete hc hne b hb x hxb)
  | .union a b, xs, h, x, hx => by
    unfold mayHoldSet at h
    cases ha : mayHoldSet o g a <;> cases hb : mayHoldSet o g b <;> simp only [ha, hb] at h
    · cases h
    · cases h
    · cases h
    · cases h
      rcases hx with hxa | hxb
      · simpa using Or.inl (mayHoldSet_complete hc hne a ha x hxa)
      · simpa using Or.inr (mayHoldSet_complete hc hne b hb x hxb)
  | .objectSome r f, xs, h, x, ⟨y, hxy, hyf⟩ =>
    mayHoldSet_exist_complete hc hne r f (mayHoldSet_complete hc hne f) h x y hxy hyf
  | .objectMin (_ + 1) r f, xs, h, x, ⟨ys, hlen, _, hpy⟩ => by
    cases ys with
    | nil => simp at hlen
    | cons y _ =>
      have ⟨hxy, hyf⟩ := hpy y (List.mem_cons_self ..)
      exact mayHoldSet_exist_complete hc hne r f (mayHoldSet_complete hc hne f) h x y hxy hyf
  | .objectExact (_ + 1) r f, xs, h, x, ⟨⟨ys, hlen, _, hpy⟩, _⟩ => by
    cases ys with
    | nil => simp at hlen
    | cons y _ =>
      have ⟨hxy, hyf⟩ := hpy y (List.mem_cons_self ..)
      exact mayHoldSet_exist_complete hc hne r f (mayHoldSet_complete hc hne f) h x y hxy hyf
  | .objectMin 0 _ _, _, h, _, _ => by cases h
  | .objectExact 0 _ _, _, h, _, _ => by cases h
  | .complement _, _, h, _, _ => by cases h
  | .oneOf _, _, h, _, _ => by cases h
  | .objectAll _ _, _, h, _, _ => by cases h
  | .objectValue _ _, _, h, _, _ => by cases h
  | .objectSelf _, _, h, _, _ => by cases h
  | .objectMax _ _ _, _, h, _, _ => by cases h
  | .dataSome _ _, _, h, _, _ => by cases h
  | .dataAll _ _, _, h, _, _ => by cases h
  | .dataValue _ _, _, h, _, _ => by cases h
  | .dataMin _ _ _, _, h, _, _ => by cases h
  | .dataMax _ _ _, _, h, _, _ => by cases h
  | .dataExact _ _ _, _, h, _, _ => by cases h

/-- Helper for `mustHold` on `∃r.f` / `≥1 r.f` / `=1 r.f`. -/
private def mustHoldSome (_o : Ontology) (g : UnravelGraph) (h : Nat)
    (r : ObjectProperty) (fOk : Nat → Bool) : Bool :=
  if Profile.objPropIRI r == bottomObjectProperty then false
  else if Profile.objPropIRI r == topObjectProperty then
    0 < g.numNodes && fOk 0
  else
    ((g.selfLoops.getD h #[]).any (fun r0 => g.rb.hasSup r0 r) && fOk h) ||
    (g.bundles.getD h #[]).any fun (rs, k) =>
      rs.any (fun r0 => g.rb.hasSup r0 r) &&
      fOk k &&
      (!bundleHitsAnyFunc g rs ||
        (g.inBundles.getD h #[]).all fun (p, pRs) =>
          !g.reusesParent pRs rs || fOk p)

/-- Helper for `mustHold` on `∀r.f` / `≤0 r.f`. -/
private def mustHoldAll (_o : Ontology) (g : UnravelGraph) (h : Nat)
    (r : ObjectProperty) (fOk : Nat → Bool) : Bool :=
  if Profile.objPropIRI r == bottomObjectProperty then true
  else if isSimpleRole g.rb r then
    ((g.rb.subs.getD r #[]).push r).all fun r0 =>
      ((g.projOut.getD h {}).getD r0 #[]).all fun k => fOk k
  else false

/-- Sound under-approximation: if `mustHold o g h e = true`, then `classHolds I x e`
    holds for EVERY infinite tree node `x : UnravelNode g` with `x.tip.val = h`. -/
def mustHold (o : Ontology) (g : UnravelGraph) (h : Nat) : ClassExpr → Bool
  | .named c => g.hasCls c h
  | .intersection a b => mustHold o g h a && mustHold o g h b
  | .union a b => mustHold o g h a || mustHold o g h b
  | .complement c =>
    match mayHoldSet o g c with
    | some xs => !xs.contains h
    | none => false
  | .objectSome r f => mustHoldSome o g h r (fun k => mustHold o g k f)
  | .objectMin 0 _ _ => true
  | .objectMin 1 r f => mustHoldSome o g h r (fun k => mustHold o g k f)
  | .objectAll r f => mustHoldAll o g h r (fun k => mustHold o g k f)
  | .objectMax 0 r f =>
    match mayHoldSet o g f with
    | some xs => mustHoldAll o g h r (fun k => !xs.contains k)
    | none => false
  | .objectMax 1 r _ => checkFuncOnGraph g r
  | .objectExact 1 r f => mustHoldSome o g h r (fun k => mustHold o g k f) && checkFuncOnGraph g r
  | .objectSelf r =>
    Profile.objPropIRI r == topObjectProperty ||
    (Profile.objPropIRI r != bottomObjectProperty &&
      (g.selfLoops.getD h #[]).any (fun r0 => g.rb.hasSup r0 r))
  | _ => false

private theorem mustHoldSome_sound {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes)
    (r : ObjectProperty) {P : UnravelNode g → Prop} {fOk : Nat → Bool}
    (ihf : ∀ (y : UnravelNode g), fOk y.tip.val = true → P y)
    (x : UnravelNode g)
    (hm : mustHoldSome o g x.tip.val r fOk = true) :
    ∃ y : UnravelNode g, objectHolds (g.toInterpretation o dm hne) r x y ∧ P y := by
  have hrb := checkUnravelConsistent_rb hc
  have hnoBot := checkUnravelConsistent_noBot hc
  unfold mustHoldSome at hm
  split at hm
  · cases hm
  · split at hm
    · rename_i htop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      refine ⟨UnravelNode.mkRoot ⟨0, hne⟩, ?_, ihf (UnravelNode.mkRoot ⟨0, hne⟩) hm.2⟩
      have htop' : Profile.objPropIRI r = topObjectProperty := beq_iff_eq.mp htop
      cases r with
      | named p => simp [Profile.objPropIRI] at htop'; subst htop'; simp [objectHolds, UnravelGraph.toInterpretation]
      | inverse p => simp [Profile.objPropIRI] at htop'; subst htop'; simp [objectHolds, UnravelGraph.toInterpretation]
    · simp only [Bool.or_eq_true] at hm
      rcases hm with hself | hbnd
      · simp only [Bool.and_eq_true] at hself
        obtain ⟨r0, hr0In, hr0Sup⟩ := array_any_iff_u.mp hself.1
        have hbase : g.baseEdge r0 x x := .inr (.inr ⟨rfl, hr0In⟩)
        have hrel : RBoxClosure o g.baseEdge r x x := g.rb.hasSup_sound hrb hr0Sup x x (.base hbase)
        exact ⟨x, (objectHolds_unravel_iff hne hnoBot r x x).mpr hrel, ihf x hself.2⟩
      · obtain ⟨⟨rs, k⟩, hmemList, hok⟩ := array_any_iff_u.mp hbnd
        simp only [Bool.and_eq_true] at hok
        obtain ⟨⟨hhasR, hkf⟩, hparAll⟩ := hok
        obtain ⟨r0, hr0In, hr0Sup⟩ := array_any_iff_u.mp hhasR
        obtain ⟨bIdx, hbLt, hbEq⟩ := List.getElem_of_mem hmemList
        have hbLt' : bIdx < (g.bundles.getD x.tip.val #[]).size := by simpa using hbLt
        have hbGet : (g.bundles.getD x.tip.val #[])[bIdx]? = some (rs, k) := by
          rw [Array.getElem?_eq_getElem hbLt']; exact congrArg some hbEq
        have hkLt : k < g.numNodes := (checkUnravelConsistent_inBundle hc x.tip.isLt hmemList).1
        rcases x with ⟨xraw, xval⟩
        cases xraw with
        | root h =>
          let y : UnravelNode g := ⟨.child (.root h) rs bIdx ⟨k, hkLt⟩, ⟨xval, hbGet, trivial⟩⟩
          have hbase : g.baseEdge r0 ⟨.root h, xval⟩ y := .inl ⟨rs, bIdx, ⟨k, hkLt⟩, rfl, hr0In⟩
          have hrel := g.rb.hasSup_sound hrb hr0Sup _ _ (.base hbase)
          exact ⟨y, (objectHolds_unravel_iff hne hnoBot r _ _).mpr hrel, ihf y hkf⟩
        | child parRaw pRs pIdx h =>
          let par : UnravelNode g := ⟨parRaw, xval.1⟩
          cases hreu : g.reusesParent pRs rs with
          | false =>
            let y : UnravelNode g := ⟨.child (.child parRaw pRs pIdx h) rs bIdx ⟨k, hkLt⟩, ⟨xval, hbGet, hreu⟩⟩
            have hbase : g.baseEdge r0 ⟨.child parRaw pRs pIdx h, xval⟩ y :=
              .inl ⟨rs, bIdx, ⟨k, hkLt⟩, rfl, hr0In⟩
            have hrel := g.rb.hasSup_sound hrb hr0Sup _ _ (.base hbase)
            exact ⟨y, (objectHolds_unravel_iff hne hnoBot r _ _).mpr hrel, ihf y hkf⟩
          | true =>
            have hinP : (par.tip.val, pRs) ∈ (g.inBundles.getD h.val #[]).toList :=
              (checkUnravelConsistent_inBundle hc par.tip.isLt (mem_of_getElem?_u xval.2.1)).2 (reusesParent_hitsAnyInvFunc hreu)
            have hbf := reusesParent_hitsAnyFunc hreu
            simp only [Bool.or_eq_true, Bool.not_eq_true', hbf, Bool.true_eq_false, false_or] at hparAll
            have hpOk := array_all_iff_u.mp hparAll (par.tip.val, pRs) hinP
            simp only [Bool.or_eq_true, Bool.not_eq_true', hreu, Bool.true_eq_false, false_or] at hpOk
            have hbase : g.baseEdge r0 ⟨.child parRaw pRs pIdx h, xval⟩ par :=
              .inr (.inl ⟨pRs, pIdx, h, rfl, rs, k, hmemList, hreu, hr0In⟩)
            have hrel := g.rb.hasSup_sound hrb hr0Sup _ _ (.base hbase)
            exact ⟨par, (objectHolds_unravel_iff hne hnoBot r _ _).mpr hrel, ihf par hpOk⟩

private theorem mustHoldAll_sound {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes)
    (r : ObjectProperty) {P : UnravelNode g → Prop} {fOk : Nat → Bool}
    (ihf : ∀ (y : UnravelNode g), fOk y.tip.val = true → P y)
    (x : UnravelNode g)
    (hm : mustHoldAll o g x.tip.val r fOk = true) :
    ∀ y : UnravelNode g, objectHolds (g.toInterpretation o dm hne) r x y → P y := by
  have hrb := checkUnravelConsistent_rb hc
  have hnoBot := checkUnravelConsistent_noBot hc
  unfold mustHoldAll at hm
  intro y hxy
  have hrel := (objectHolds_unravel_iff hne hnoBot r x y).mp hxy
  split at hm
  · rename_i hbot; exact absurd (beq_iff_eq.mp hbot) (hnoBot r x y hrel)
  · split at hm
    · rename_i hsimp
      obtain ⟨r0, hr0Sup, hdir⟩ := (rboxClosure_simple hrb hsimp hrel).1 (g.rb.hasSup_refl r)
      have hr0Mem : r0 ∈ ((g.rb.subs.getD r #[]).push r).toList := by
        rcases g.rb.subs_complete hrb hr0Sup with rfl | hsub
        · simp
        · simp [hsub]
      have hr0Ok := array_all_iff_u.mp hm r0 hr0Mem
      rcases hdir with hfwd | hbwd
      · have hp := checkUnravelConsistent_proj hc (tip_baseEdge hfwd)
        exact ihf y (array_all_iff_u.mp hr0Ok y.tip.val hp.1)
      · have hp := checkUnravelConsistent_proj hc (tip_baseEdge hbwd)
        have hmem : y.tip.val ∈ ((g.projOut.getD x.tip.val {}).getD r0 #[]).toList := by
          simpa [objectProperty_converse_converse] using hp.2.2.1
        exact ihf y (array_all_iff_u.mp hr0Ok y.tip.val hmem)
    · cases hm

theorem mustHold_sound {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes) :
    ∀ (e : ClassExpr) (x : UnravelNode g),
      mustHold o g x.tip.val e = true →
      classHolds (g.toInterpretation o dm hne) x e
  | .named c, x, hm => by simpa [mustHold, classHolds, UnravelGraph.toInterpretation] using hm
  | .intersection a b, x, hm => by
    simp only [mustHold, Bool.and_eq_true] at hm
    exact ⟨mustHold_sound hc hne a x hm.1, mustHold_sound hc hne b x hm.2⟩
  | .union a b, x, hm => by
    simp only [mustHold, Bool.or_eq_true] at hm
    rcases hm with ha | hb
    · exact .inl (mustHold_sound hc hne a x ha)
    · exact .inr (mustHold_sound hc hne b x hb)
  | .complement c, x, hm => by
    unfold mustHold at hm
    cases hms : mayHoldSet o g c with
    | none => simp [hms] at hm
    | some xs =>
      simp only [hms, Bool.not_eq_true'] at hm
      intro hcx
      have hmem := mayHoldSet_complete hc hne c hms x hcx
      have hcon : xs.contains x.tip.val = true := array_contains_iff_u.mpr hmem
      rw [hm] at hcon; cases hcon
  | .objectSome r f, x, hm =>
    mustHoldSome_sound hc hne r (mustHold_sound hc hne f) x hm
  | .objectMin 0 _ _, _, _ => ⟨[], rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | .objectMin 1 r f, x, hm => by
    obtain ⟨y, hxy, hyf⟩ := mustHoldSome_sound hc hne r (mustHold_sound hc hne f) x hm
    exact ⟨[y], rfl, List.pairwise_singleton _ _, fun z hz => (List.mem_singleton.mp hz) ▸ ⟨hxy, hyf⟩⟩
  | .objectAll r f, x, hm =>
    mustHoldAll_sound hc hne r (mustHold_sound hc hne f) x hm
  | .objectMax 0 r f, x, hm => by
    simp only [mustHold] at hm
    cases hms : mayHoldSet o g f with
    | none => simp [hms] at hm
    | some xs =>
      simp only [hms] at hm
      have hall := mustHoldAll_sound (dm := dm) hc hne r (P := fun y => ¬ classHolds (g.toInterpretation o dm hne) y f)
        (fun y hy hfy => by
          have hmem := mayHoldSet_complete hc hne f hms y hfy
          have hcon : xs.contains y.tip.val = true := array_contains_iff_u.mpr hmem
          have hyf : xs.contains y.tip.val = false := (Bool.not_eq_true' _).mp hy
          rw [hyf] at hcon; cases hcon) x hm
      intro ⟨ys, hlen, _, hpy⟩
      cases ys with
      | nil => simp at hlen
      | cons y _ =>
        have ⟨hxy, hyf⟩ := hpy y (List.mem_cons_self ..)
        exact hall y hxy hyf
  | .objectMax 1 r _, x, hm => by
    have hnoBot := checkUnravelConsistent_noBot hc
    have hfunc := checkFuncOnGraph_sound hc hm
    intro ⟨xs, hlen, hnd, hpx⟩
    cases xs with
    | nil => simp at hlen
    | cons y1 tl =>
      cases tl with
      | nil => simp at hlen
      | cons y2 _ =>
        have h1 := (objectHolds_unravel_iff hne hnoBot r x y1).mp (hpx y1 (by simp)).1
        have h2 := (objectHolds_unravel_iff hne hnoBot r x y2).mp (hpx y2 (by simp)).1
        have heq := hfunc x y1 y2 h1 h2
        subst heq
        have hne12 := (List.nodup_cons.mp hnd).1
        exact hne12 (by simp)
  | .objectExact 1 r f, x, hm => by
    simp only [mustHold, Bool.and_eq_true] at hm
    constructor
    · obtain ⟨y, hxy, hyf⟩ := mustHoldSome_sound hc hne r (mustHold_sound hc hne f) x hm.1
      exact ⟨[y], rfl, List.pairwise_singleton _ _, fun z hz => (List.mem_singleton.mp hz) ▸ ⟨hxy, hyf⟩⟩
    · have hnoBot := checkUnravelConsistent_noBot hc
      have hfunc := checkFuncOnGraph_sound hc hm.2
      intro ⟨xs, hlen, hnd, hpx⟩
      cases xs with
      | nil => simp at hlen
      | cons y1 tl =>
        cases tl with
        | nil => simp at hlen
        | cons y2 _ =>
          have h1 := (objectHolds_unravel_iff hne hnoBot r x y1).mp (hpx y1 (by simp)).1
          have h2 := (objectHolds_unravel_iff hne hnoBot r x y2).mp (hpx y2 (by simp)).1
          have heq := hfunc x y1 y2 h1 h2
          subst heq
          have hne12 := (List.nodup_cons.mp hnd).1
          exact hne12 (by simp)
  | .objectSelf r, x, hm => by
    have hrb := checkUnravelConsistent_rb hc
    have hnoBot := checkUnravelConsistent_noBot hc
    unfold mustHold at hm
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hm
    rcases hm with htop | ⟨_, hself⟩
    · have htop' : Profile.objPropIRI r = topObjectProperty := beq_iff_eq.mp htop
      cases r with
      | named p => simp [Profile.objPropIRI] at htop'; subst htop'; simp [classHolds, objectHolds, UnravelGraph.toInterpretation]
      | inverse p => simp [Profile.objPropIRI] at htop'; subst htop'; simp [classHolds, objectHolds, UnravelGraph.toInterpretation]
    · obtain ⟨r0, hr0In, hr0Sup⟩ := array_any_iff_u.mp hself
      have hbase : g.baseEdge r0 x x := .inr (.inr ⟨rfl, hr0In⟩)
      have hrel := g.rb.hasSup_sound hrb hr0Sup x x (.base hbase)
      exact (objectHolds_unravel_iff hne hnoBot r x x).mpr hrel
  | .objectMin (_ + 2) _ _, _, hm => by simp [mustHold] at hm
  | .objectMax (_ + 2) _ _, _, hm => by simp [mustHold] at hm
  | .objectExact 0 _ _, _, hm => by simp [mustHold] at hm
  | .objectExact (_ + 2) _ _, _, hm => by simp [mustHold] at hm
  | .oneOf _, _, hm => by simp [mustHold] at hm
  | .objectValue _ _, _, hm => by simp [mustHold] at hm
  | .dataSome _ _, _, hm => by simp [mustHold] at hm
  | .dataAll _ _, _, hm => by simp [mustHold] at hm
  | .dataValue _ _, _, hm => by simp [mustHold] at hm
  | .dataMin _ _ _, _, hm => by simp [mustHold] at hm
  | .dataMax _ _ _, _, hm => by simp [mustHold] at hm
  | .dataExact _ _ _, _, hm => by simp [mustHold] at hm

/-- Check `a ⊑ b` on the infinite unravelled model `UnravelNode g`. -/
def checkUnravelSub (o : Ontology) (g : UnravelGraph) (a b : ClassExpr) : Bool :=
  match mayHoldSet o g a with
  | some xs => xs.all fun h => mustHold o g h b
  | none => allRangeSeq (fun h => mustHold o g h b) 0 g.numNodes

private theorem checkUnravelSub_sound {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes) {a b : ClassExpr}
    (hchk : checkUnravelSub o g a b = true) :
    ∀ x : UnravelNode g, classHolds (g.toInterpretation o dm hne) x a →
      classHolds (g.toInterpretation o dm hne) x b := by
  intro x hxa
  unfold checkUnravelSub at hchk
  cases hms : mayHoldSet o g a with
  | none =>
    rw [hms] at hchk
    exact mustHold_sound hc hne b x ((allRangeSeq_iff ..).mp hchk x.tip.val (Nat.zero_le _) x.tip.isLt)
  | some xs =>
    rw [hms] at hchk
    have hmem := mayHoldSet_complete hc hne a hms x hxa
    exact mustHold_sound hc hne b x (array_all_iff_u.mp hchk x.tip.val hmem)

private def checkUnravelDisjoint (o : Ontology) (g : UnravelGraph) : List ClassExpr → Bool
  | [] => true
  | a :: rest =>
    rest.all (fun b => checkUnravelSub o g (.intersection a b) (.named nothing)) &&
    checkUnravelDisjoint o g rest

private theorem checkUnravelDisjoint_sound {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes) :
    ∀ cs : List ClassExpr, checkUnravelDisjoint o g cs = true →
      cs.Pairwise fun a b => ∀ x : UnravelNode g,
        ¬ (classHolds (g.toInterpretation o dm hne) x a ∧ classHolds (g.toInterpretation o dm hne) x b)
  | [], _ => List.Pairwise.nil
  | a :: rest, hchk => by
    simp only [checkUnravelDisjoint, Bool.and_eq_true, List.all_eq_true] at hchk
    refine List.pairwise_cons.mpr ⟨fun b hb x ⟨hxa, hxb⟩ => ?_, checkUnravelDisjoint_sound hc hne rest hchk.2⟩
    have hbot := checkUnravelSub_sound hc hne (hchk.1 b hb) x ⟨hxa, hxb⟩
    exact (g.toInterpretation o dm hne).nothingExt x hbot

/-- Check a single `Axiom` of `o` on `UnravelNode g`.
    All RBox axioms (`subObjectProperty`, `equivalentObjectProperties`, `inverseObjectProperties`,
    `symmetricObjectProperty`, `transitiveObjectProperty`, `subObjectPropertyChain`,
    `reflexiveObjectProperty`) hold automatically by `RBoxClosure` + `checkRBoxInfo`. -/
def checkUnravelAxiom (o : Ontology) (g : UnravelGraph) : Axiom → Bool
  | .subClassOf a b => checkUnravelSub o g a b
  | .equivalentClasses cs =>
    match cs with
    | [] | [_] => true
    | c0 :: rest => rest.all fun c => checkUnravelSub o g c0 c && checkUnravelSub o g c c0
  | .disjointClasses cs => checkUnravelDisjoint o g cs
  | .subObjectProperty _ _ => true
  | .equivalentObjectProperties _ => true
  | .inverseObjectProperties _ _ => true
  | .symmetricObjectProperty _ => true
  | .transitiveObjectProperty _ => true
  | .subObjectPropertyChain _ _ => true
  | .reflexiveObjectProperty _ => true
  | .functionalObjectProperty r => checkFuncOnGraph g r
  | .inverseFunctionalObjectProperty r => checkFuncOnGraph g r.converse
  | .objectPropertyDomain r dom =>
    let allNodes := Array.range g.numNodes
    if Profile.objPropIRI r == bottomObjectProperty then true
    else if Profile.objPropIRI r == topObjectProperty then
      allRangeSeq (fun h => mustHold o g h dom) 0 g.numNodes
    else if isSimpleRole g.rb r then
      (simplePredecessors g r allNodes).all fun h => mustHold o g h dom
    else if g.rb.transRoles.contains r then
      let reach := computeBackwardReachTrans g r allNodes
      if checkReachClosedTrans g r allNodes reach then
        reach.toList.toArray.all fun h => mustHold o g h dom
      else allRangeSeq (fun h => mustHold o g h dom) 0 g.numNodes
    else
      let reach := computeBackwardReach g r allNodes
      if checkReachClosed g r allNodes reach then
        (reach.getD r {}).toList.toArray.all fun h => mustHold o g h dom
      else allRangeSeq (fun h => mustHold o g h dom) 0 g.numNodes
  | .objectPropertyRange r rng =>
    let allNodes := Array.range g.numNodes
    let rc := r.converse
    if Profile.objPropIRI rc == bottomObjectProperty then true
    else if Profile.objPropIRI rc == topObjectProperty then
      allRangeSeq (fun h => mustHold o g h rng) 0 g.numNodes
    else if isSimpleRole g.rb rc then
      (simplePredecessors g rc allNodes).all fun h => mustHold o g h rng
    else if g.rb.transRoles.contains rc then
      let reach := computeBackwardReachTrans g rc allNodes
      if checkReachClosedTrans g rc allNodes reach then
        reach.toList.toArray.all fun h => mustHold o g h rng
      else allRangeSeq (fun h => mustHold o g h rng) 0 g.numNodes
    else
      let reach := computeBackwardReach g rc allNodes
      if checkReachClosed g rc allNodes reach then
        (reach.getD rc {}).toList.toArray.all fun h => mustHold o g h rng
      else allRangeSeq (fun h => mustHold o g h rng) 0 g.numNodes
  | _ => false

private theorem mem_array_range {n k : Nat} (hk : k < n) : k ∈ (Array.range n).toList := by
  have hlen : k < (Array.range n).size := by simpa using hk
  have hget : (Array.range n)[k] = k := Array.getElem_range hlen
  rw [← hget]
  exact Array.getElem_mem_toList hlen

private theorem checkUnravelDomain_sound {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hc : checkUnravelConsistent o g w = true) (hne : 0 < g.numNodes)
    {r : ObjectProperty} {dom : ClassExpr}
    (hchk : (let allNodes := Array.range g.numNodes
      if Profile.objPropIRI r == bottomObjectProperty then true
      else if Profile.objPropIRI r == topObjectProperty then
        allRangeSeq (fun h => mustHold o g h dom) 0 g.numNodes
      else if isSimpleRole g.rb r then
        (simplePredecessors g r allNodes).all fun h => mustHold o g h dom
      else if g.rb.transRoles.contains r then
        let reach := computeBackwardReachTrans g r allNodes
        if checkReachClosedTrans g r allNodes reach then
          reach.toList.toArray.all fun h => mustHold o g h dom
        else allRangeSeq (fun h => mustHold o g h dom) 0 g.numNodes
      else
        let reach := computeBackwardReach g r allNodes
        if checkReachClosed g r allNodes reach then
          (reach.getD r {}).toList.toArray.all fun h => mustHold o g h dom
        else allRangeSeq (fun h => mustHold o g h dom) 0 g.numNodes) = true)
    (x y : UnravelNode g) (hxy : objectHolds (g.toInterpretation o dm hne) r x y) :
    classHolds (g.toInterpretation o dm hne) x dom := by
  have hrb := checkUnravelConsistent_rb hc
  have hnoBot := checkUnravelConsistent_noBot hc
  have hrel := (objectHolds_unravel_iff hne hnoBot r x y).mp hxy
  dsimp only at hchk
  split at hchk
  · rename_i hbot; exact absurd (beq_iff_eq.mp hbot) (hnoBot _ _ _ hrel)
  · split at hchk
    · exact mustHold_sound hc hne dom x ((allRangeSeq_iff ..).mp hchk x.tip.val (Nat.zero_le _) x.tip.isLt)
    · split at hchk
      · rename_i hsimp
        obtain ⟨r0, hr0Sup, hdir⟩ := (rboxClosure_simple hrb hsimp hrel).1 (g.rb.hasSup_refl r)
        have hyIn : y.tip.val ∈ (Array.range g.numNodes).toList := mem_array_range y.tip.isLt
        rcases hdir with hfwd | hbwd
        · have hp := checkUnravelConsistent_proj hc (tip_baseEdge hfwd)
          exact mustHold_sound hc hne dom x (array_all_iff_u.mp hchk x.tip.val (simplePredecessors_mem hc hr0Sup hp.2.1 hyIn))
        · have hp := checkUnravelConsistent_proj hc (tip_baseEdge hbwd)
          have hinv : x.tip.val ∈ ((g.projIn.getD y.tip.val {}).getD r0 #[]).toList := by
            simpa [objectProperty_converse_converse] using hp.2.2.2
          exact mustHold_sound hc hne dom x (array_all_iff_u.mp hchk x.tip.val (simplePredecessors_mem hc hr0Sup hinv hyIn))
      · split at hchk
        · split at hchk
          · rename_i hclosed
            have hprojRel : RBoxClosure o g.projBase r x.tip y.tip :=
              rboxClosure_map UnravelNode.tip (fun _ _ _ hb => tip_baseEdge hb) hrel
            have hin := ((checkReachClosedTrans_sound hc hclosed hprojRel).1 (g.rb.hasSup_refl r)).1 (mem_array_range y.tip.isLt)
            have hmem : x.tip.val ∈ (computeBackwardReachTrans g r (Array.range g.numNodes)).toList.toArray.toList := by
              have := Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hin)
              simpa using this
            exact mustHold_sound hc hne dom x (array_all_iff_u.mp hchk x.tip.val hmem)
          · exact mustHold_sound hc hne dom x ((allRangeSeq_iff ..).mp hchk x.tip.val (Nat.zero_le _) x.tip.isLt)
        · split at hchk
          · rename_i hclosed
            have hprojRel : RBoxClosure o g.projBase r x.tip y.tip :=
              rboxClosure_map UnravelNode.tip (fun _ _ _ hb => tip_baseEdge hb) hrel
            have hin := ((checkReachClosed_sound hc hclosed hprojRel).1 (g.rb.hasSup_refl r)).1 (mem_array_range y.tip.isLt)
            have hmem : x.tip.val ∈ (computeBackwardReach g r (Array.range g.numNodes) |>.getD r {}).toList.toArray.toList := by
              have := Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hin)
              simpa using this
            exact mustHold_sound hc hne dom x (array_all_iff_u.mp hchk x.tip.val hmem)
          · exact mustHold_sound hc hne dom x ((allRangeSeq_iff ..).mp hchk x.tip.val (Nat.zero_le _) x.tip.isLt)

/-- Parallel kernel-verified model checker for `o` on the infinite unravelled model `UnravelNode g`. -/
def checkUnravelModel (o : Ontology) (g : UnravelGraph) (numWorkers : Nat := 8) : Bool :=
  let axArr := o.toArray
  checkUnravelConsistent o g numWorkers &&
  allRangePar axArr.size (fun idx =>
    match axArr[idx]? with
    | some ax => checkUnravelAxiom o g ax
    | none => false) numWorkers

theorem checkUnravelConsistent_workers_eq (o : Ontology) (g : UnravelGraph) (w : Nat) :
    checkUnravelConsistent o g w = checkUnravelConsistent o g 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkUnravelConsistent, Bool.and_eq_true, allRangePar_iff]

theorem checkUnravelModel_workers_eq (o : Ontology) (g : UnravelGraph) (w : Nat) :
    checkUnravelModel o g w = checkUnravelModel o g 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkUnravelModel, Bool.and_eq_true, checkUnravelConsistent_workers_eq, allRangePar_iff]

/-- Headline soundness theorem for `checkUnravelModel`:
    whenever `checkUnravelModel o g w = true`, the infinite unravelled interpretation
    `g.toInterpretation o dm hne` satisfies EVERY axiom of `o`. -/
theorem checkUnravelModel_sound {dm : DatatypeMap} {o : Ontology} {g : UnravelGraph} {w : Nat}
    (hcheck : checkUnravelModel o g w = true) :
    ∃ hne : 0 < g.numNodes, satisfies (g.toInterpretation o dm hne) o := by
  unfold checkUnravelModel at hcheck
  simp only [Bool.and_eq_true, allRangePar_iff] at hcheck
  obtain ⟨hc, haxs⟩ := hcheck
  have hne := checkUnravelConsistent_hne hc
  have hnoBot := checkUnravelConsistent_noBot hc
  have hrb := checkUnravelConsistent_rb hc
  have hnoLongChain : ∀ rs s, Axiom.subObjectPropertyChain rs s ∈ o → rs = [] ∨ ∃ r, rs = [r] := by
    unfold checkRBoxInfo at hrb
    simp only [Bool.and_eq_true] at hrb
    intro rs s hmem
    have h1 := array_all_iff_u.mp hrb.2 (.subObjectPropertyChain rs s) (by simpa using hmem)
    simp only [Bool.and_eq_true] at h1
    cases rs with
    | nil => exact .inl rfl
    | cons r tl =>
      cases tl with
      | nil => exact .inr ⟨r, rfl⟩
      | cons _ _ => simp at h1
  refine ⟨hne, fun ax hax => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hax
  have hidx' : idx < o.toArray.size := by simpa using hidx
  have hchk := haxs idx hidx'
  have hget : o.toArray[idx]? = some o[idx] := by
    rw [Array.getElem?_eq_getElem hidx']; rfl
  rw [hget] at hchk
  cases haxEq : o[idx] with
  | subClassOf a b =>
    rw [haxEq] at hchk
    exact checkUnravelSub_sound hc hne hchk
  | equivalentClasses cs =>
    rw [haxEq] at hchk
    cases cs with
    | nil => intro a ha; cases ha
    | cons c0 rest =>
      cases rest with
      | nil =>
        intro a ha b hb x
        have := List.mem_singleton.mp ha; have := List.mem_singleton.mp hb
        subst_vars; rfl
      | cons c1 tl =>
        simp only [checkUnravelAxiom, List.all_eq_true, Bool.and_eq_true] at hchk
        have hiff0 : ∀ c ∈ c0 :: c1 :: tl, ∀ x : UnravelNode g,
            classHolds (g.toInterpretation o dm hne) x c0 ↔
            classHolds (g.toInterpretation o dm hne) x c := by
          intro c hcMem x
          rcases List.mem_cons.mp hcMem with rfl | hrest
          · rfl
          · have hp := hchk c hrest
            exact ⟨checkUnravelSub_sound hc hne hp.1 x, checkUnravelSub_sound hc hne hp.2 x⟩
        intro a ha b hb x
        exact (hiff0 a ha x).symm.trans (hiff0 b hb x)
  | disjointClasses cs =>
    rw [haxEq] at hchk
    exact checkUnravelDisjoint_sound hc hne cs hchk
  | subObjectProperty r s =>
    have hmem : Axiom.subObjectProperty r s ∈ o := haxEq ▸ hax
    intro x y hxy
    exact (objectHolds_unravel_iff hne hnoBot s x y).mpr
      (.sub hmem ((objectHolds_unravel_iff hne hnoBot r x y).mp hxy))
  | equivalentObjectProperties rs =>
    have hmem : Axiom.equivalentObjectProperties rs ∈ o := haxEq ▸ hax
    intro r hr s hs x y
    constructor
    · intro hxy
      exact (objectHolds_unravel_iff hne hnoBot s x y).mpr
        (.equiv hmem hr hs ((objectHolds_unravel_iff hne hnoBot r x y).mp hxy))
    · intro hxy
      exact (objectHolds_unravel_iff hne hnoBot r x y).mpr
        (.equiv hmem hs hr ((objectHolds_unravel_iff hne hnoBot s x y).mp hxy))
  | inverseObjectProperties r s =>
    have hmem : Axiom.inverseObjectProperties r s ∈ o := haxEq ▸ hax
    intro x y
    constructor
    · intro hxy
      exact (objectHolds_unravel_iff hne hnoBot s y x).mpr
        (.inv_lr hmem ((objectHolds_unravel_iff hne hnoBot r x y).mp hxy))
    · intro hyx
      exact (objectHolds_unravel_iff hne hnoBot r x y).mpr
        (.inv_rl hmem ((objectHolds_unravel_iff hne hnoBot s y x).mp hyx))
  | symmetricObjectProperty r =>
    have hmem : Axiom.symmetricObjectProperty r ∈ o := haxEq ▸ hax
    intro x y hxy
    exact (objectHolds_unravel_iff hne hnoBot r y x).mpr
      (.symm hmem ((objectHolds_unravel_iff hne hnoBot r x y).mp hxy))
  | transitiveObjectProperty r =>
    have hmem : Axiom.transitiveObjectProperty r ∈ o := haxEq ▸ hax
    intro x y z hxy hyz
    exact (objectHolds_unravel_iff hne hnoBot r x z).mpr
      (.trans hmem
        ((objectHolds_unravel_iff hne hnoBot r x y).mp hxy)
        ((objectHolds_unravel_iff hne hnoBot r y z).mp hyz))
  | subObjectPropertyChain rs s =>
    have hmem : Axiom.subObjectPropertyChain rs s ∈ o := haxEq ▸ hax
    intro x y hpath
    rcases hnoLongChain rs s hmem with rfl | ⟨r, rfl⟩
    · simp only [rolePath] at hpath; subst hpath
      exact (objectHolds_unravel_iff hne hnoBot s x x).mpr (.chain0 hmem)
    · simp only [rolePath] at hpath
      obtain ⟨z, hxz, rfl⟩ := hpath
      exact (objectHolds_unravel_iff hne hnoBot s x z).mpr
        (.chain1 hmem ((objectHolds_unravel_iff hne hnoBot r x z).mp hxz))
  | reflexiveObjectProperty r =>
    have hmem : Axiom.reflexiveObjectProperty r ∈ o := haxEq ▸ hax
    intro x
    exact (objectHolds_unravel_iff hne hnoBot r x x).mpr (.refl hmem)
  | functionalObjectProperty r =>
    rw [haxEq] at hchk
    intro x y1 y2 h1 h2
    exact checkFuncOnGraph_sound hc hchk x y1 y2
      ((objectHolds_unravel_iff hne hnoBot r x y1).mp h1)
      ((objectHolds_unravel_iff hne hnoBot r x y2).mp h2)
  | inverseFunctionalObjectProperty r =>
    rw [haxEq] at hchk
    intro x y1 y2 h1 h2
    have h1' : objectHolds (g.toInterpretation o dm hne) r.converse x y1 := by
      cases r <;> exact h1
    have h2' : objectHolds (g.toInterpretation o dm hne) r.converse x y2 := by
      cases r <;> exact h2
    exact checkFuncOnGraph_sound hc hchk x y1 y2
      ((objectHolds_unravel_iff hne hnoBot r.converse x y1).mp h1')
      ((objectHolds_unravel_iff hne hnoBot r.converse x y2).mp h2')
  | objectPropertyDomain r dom =>
    rw [haxEq] at hchk
    intro x y hxy
    exact checkUnravelDomain_sound hc hne hchk x y hxy
  | objectPropertyRange r rng =>
    rw [haxEq] at hchk
    intro x y hxy
    have hyx : objectHolds (g.toInterpretation o dm hne) r.converse y x := by
      cases r <;> exact hxy
    exact checkUnravelDomain_sound hc hne hchk y x hyx
  | _ => rw [haxEq] at hchk; cases hchk

/-! ### 8. Untrusted `buildUnravelGraph` Constructor -/

private def dedupSortNatU (xs : Array Nat) : Array Nat := Id.run do
  if xs.size ≤ 1 then return xs
  let sorted := xs.mergeSort (· ≤ ·)
  let mut out : Array Nat := Array.mkEmpty sorted.size
  let mut prev : Nat := sorted[0]!
  out := out.push prev
  for i in [1:sorted.size] do
    let v := sorted[i]!
    if v != prev then
      out := out.push v
      prev := v
  return out

/-- Build verified-ready `RBoxInfo` from ontology `o` in $O(|R|^2)$. -/
def buildRBoxInfo (o : Ontology) : RBoxInfo := Id.run do
  let axArr := o.toArray
  let mut direct : Std.HashMap ObjectProperty (Array (ObjectProperty × RStepJust)) := {}
  let mut transRoles : Std.HashSet ObjectProperty := {}
  let mut reflRoles : Std.HashSet ObjectProperty := {}
  let mut allRoles : Std.HashSet ObjectProperty := {}
  let addDir := fun (a b : ObjectProperty) (j : RStepJust)
      (direct : Std.HashMap ObjectProperty (Array (ObjectProperty × RStepJust)))
      (allRoles : Std.HashSet ObjectProperty) =>
    let allRoles := (allRoles.insert a).insert b
    let direct := direct.alter a (fun o => some ((o.getD #[]).push (b, j)))
    (direct, allRoles)
  for axIdx in [0:axArr.size] do
    if let some ax := axArr[axIdx]? then
      match ax with
      | .subObjectProperty a b =>
        (direct, allRoles) := addDir a b (.sub axIdx false) direct allRoles
        (direct, allRoles) := addDir a.converse b.converse (.sub axIdx true) direct allRoles
      | .equivalentObjectProperties rs =>
        for a in rs do
          for b in rs do
            if a != b then
              (direct, allRoles) := addDir a b (.equiv axIdx false) direct allRoles
              (direct, allRoles) := addDir a.converse b.converse (.equiv axIdx true) direct allRoles
      | .inverseObjectProperties a b =>
        (direct, allRoles) := addDir a b.converse (.inv axIdx false false) direct allRoles
        (direct, allRoles) := addDir a.converse b (.inv axIdx false true) direct allRoles
        (direct, allRoles) := addDir b a.converse (.inv axIdx true false) direct allRoles
        (direct, allRoles) := addDir b.converse a (.inv axIdx true true) direct allRoles
      | .symmetricObjectProperty a =>
        (direct, allRoles) := addDir a a.converse (.symm axIdx false) direct allRoles
        (direct, allRoles) := addDir a.converse a (.symm axIdx true) direct allRoles
      | .transitiveObjectProperty a =>
        transRoles := (transRoles.insert a).insert a.converse
        allRoles := (allRoles.insert a).insert a.converse
      | .subObjectPropertyChain [] b =>
        reflRoles := (reflRoles.insert b).insert b.converse
        allRoles := (allRoles.insert b).insert b.converse
      | .subObjectPropertyChain [a] b =>
        (direct, allRoles) := addDir a b (.chain1 axIdx false) direct allRoles
        (direct, allRoles) := addDir a.converse b.converse (.chain1 axIdx true) direct allRoles
      | .reflexiveObjectProperty a =>
        reflRoles := (reflRoles.insert a).insert a.converse
        allRoles := (allRoles.insert a).insert a.converse
      | _ => pure ()

  let mut steps : Array RStepFact := #[]
  let mut stepIdx : Std.HashMap (ObjectProperty × ObjectProperty) Nat := {}
  let mut sups : Std.HashMap ObjectProperty (Array ObjectProperty) := {}
  let mut subs : Std.HashMap ObjectProperty (Array ObjectProperty) := {}

  for r in allRoles do
    let rIdx ← do
      match stepIdx[(r, r)]? with
      | some ri => pure ri
      | none =>
        let ri := steps.size
        steps := steps.push { r := r, s := r, just := .refl }
        stepIdx := stepIdx.insert (r, r) ri
        pure ri
    let mut visited : Std.HashSet ObjectProperty := ({} : Std.HashSet ObjectProperty).insert r
    let mut queue : Array (ObjectProperty × Nat) := #[(r, rIdx)]
    let mut head : Nat := 0
    let mut rSups : Array ObjectProperty := #[]
    while head < queue.size do
      let (cur, curIdx) := queue[head]!
      head := head + 1
      for (nxt, j) in direct.getD cur #[] do
        if !visited.contains nxt then
          visited := visited.insert nxt
          let newIdx ← do
            match stepIdx[(r, nxt)]? with
            | some existing => pure existing
            | none =>
              let dirIdx ← do
                match stepIdx[(cur, nxt)]? with
                | some di => pure di
                | none =>
                  let di := steps.size
                  steps := steps.push { r := cur, s := nxt, just := j }
                  stepIdx := stepIdx.insert (cur, nxt) di
                  pure di
              if cur == r then pure dirIdx
              else
                let ti := steps.size
                steps := steps.push { r := r, s := nxt, just := .trans curIdx dirIdx }
                stepIdx := stepIdx.insert (r, nxt) ti
                pure ti
          rSups := rSups.push nxt
          subs := subs.alter nxt (fun o => some ((o.getD #[]).push r))
          queue := queue.push (nxt, newIdx)
    if !rSups.isEmpty then
      sups := sups.insert r rSups

  return { steps := steps, sups := sups, subs := subs, transRoles := transRoles, reflRoles := reflRoles }

/-- Construct an `UnravelGraph` and singleton witness map from `(o, norm, cert)` in $O(|G| + |E|)$.
    Zero node copying, zero transitive edge materialization. -/
def buildUnravelGraph (o : Ontology) (norm : NormResult) (cert : CBCert) :
    UnravelGraph × Std.HashMap IRI Nat := Id.run do
  let nCtx := cert.contexts.size
  let mut ctxDerived : Array (Std.HashSet Nat) := Array.replicate nCtx {}
  for sf in cert.subFacts do
    if sf.h < nCtx then
      ctxDerived := ctxDerived.modify sf.h (·.insert sf.c)

  let mut oldToNew : Array (Option Nat) := Array.replicate nCtx none
  let mut newToOld : Array Nat := #[]
  for h in [0:nCtx] do
    if !(ctxDerived[h]!).contains 1 then
      let nid := newToOld.size
      oldToNew := oldToNew.set! h (some nid)
      newToOld := newToOld.push h

  let numNodes := newToOld.size
  let rb := buildRBoxInfo o
  if numNodes == 0 then
    return ({ numNodes := 0, nodeClasses := #[], clsNodes := {}, bundles := #[],
              selfLoops := #[], funcRoles := #[], funcRoleSet := {}, rb := rb,
              projOut := #[], projIn := #[], inBundles := #[] }, {})

  -- Collect all declared functional / inverse-functional / maxOne roles
  let mut funcRoles : Array ObjectProperty := #[]
  let mut funcSet : Std.HashSet ObjectProperty := {}
  let addFunc := fun (f : ObjectProperty)
      (funcRoles : Array ObjectProperty) (funcSet : Std.HashSet ObjectProperty) =>
    if funcSet.contains f then (funcRoles, funcSet)
    else (funcRoles.push f, funcSet.insert f)
  let rec collectMaxOne (e : ClassExpr) (acc : Array ObjectProperty × Std.HashSet ObjectProperty) :
      Array ObjectProperty × Std.HashSet ObjectProperty :=
    match e with
    | .objectMax 1 r c | .objectExact 1 r c =>
      collectMaxOne c (addFunc r acc.1 acc.2)
    | .complement c | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
      collectMaxOne c acc
    | .intersection a b | .union a b => collectMaxOne b (collectMaxOne a acc)
    | _ => acc
  for ax in o do
    match ax with
    | .functionalObjectProperty r => (funcRoles, funcSet) := addFunc r funcRoles funcSet
    | .inverseFunctionalObjectProperty r => (funcRoles, funcSet) := addFunc r.converse funcRoles funcSet
    | .subClassOf a b => (funcRoles, funcSet) := collectMaxOne b (collectMaxOne a (funcRoles, funcSet))
    | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
      for c in cs do (funcRoles, funcSet) := collectMaxOne c (funcRoles, funcSet)
    | _ => pure ()

  -- Drop links superseded by a stronger live `allProp` or `siblingMerge` link
  let mut superseded : Array Bool := Array.replicate cert.linkFacts.size false
  for lf in cert.linkFacts do
    if lf.h < nCtx && lf.k < nCtx && (oldToNew[lf.h]!).isSome && (oldToNew[lf.k]!).isSome then
      match lf.just with
      | .allProp prevIdx _ =>
        if prevIdx < superseded.size then superseded := superseded.set! prevIdx true
      | .siblingMerge _ _ l1Idx _ _ l2Idx _ _ =>
        if l1Idx < superseded.size then superseded := superseded.set! l1Idx true
        if l2Idx < superseded.size && cert.linkFacts[l2Idx]!.r == lf.r then
          superseded := superseded.set! l2Idx true
      | _ => pure ()

  -- Group live non-superseded links by `(u, op)`
  let mut linksByUO : Std.HashMap (Nat × ObjectProperty) (Array Nat) := {}
  for lIdx in [0:cert.linkFacts.size] do
    if superseded[lIdx]! then continue
    let lf := cert.linkFacts[lIdx]!
    if lf.h < nCtx && lf.k < nCtx then
      if let (some u, some v) := (oldToNew[lf.h]!, oldToNew[lf.k]!) then
        match norm.table.roles[lf.r]? with
        | some [op] =>
          let iri := Profile.objPropIRI op
          if iri != topObjectProperty && iri != bottomObjectProperty then
            linksByUO := linksByUO.alter (u, op) (fun o => some ((o.getD #[]).push v))
        | _ => pure ()

  -- Precompute functional superroles for each `ObjectProperty` using `funcSet` in $O(|\text{sups}|)$
  let funcSupsOf := fun (op : ObjectProperty) =>
    ((rb.sups.getD op #[]).push op).filter fun f => funcSet.contains f
  let hitsAnyFuncLocal := fun (rs : Array ObjectProperty) =>
    rs.any fun r => ((rb.sups.getD r #[]).push r).any fun f => funcSet.contains f
  let hitsAnyInvFuncLocal := fun (rs : Array ObjectProperty) =>
    rs.any fun r => ((rb.sups.getD r.converse #[]).push r.converse).any fun f => funcSet.contains f

  let mut rawByU : Array (Array (ObjectProperty × Nat)) := Array.replicate numNodes #[]
  for ((u, op), vsRaw) in linksByUO.toList do
    let vs := dedupSortNatU vsRaw
    let chosenVs :=
      if vs.size > 1 && vs.size ≤ 256 then
        vs.filter fun v =>
          let kv := newToOld[v]!
          !(vs.any fun v' =>
            let kv' := newToOld[v']!
            v' != v &&
            (cert.contexts[kv]!.all fun e => (ctxDerived[kv']!).contains e) &&
            (!(cert.contexts[kv']!.all fun e => (ctxDerived[kv]!).contains e) || v < v'))
      else vs
    for v in chosenVs do
      rawByU := rawByU.modify u (·.push (op, v))

  -- Group outgoing links per node `u` into functional-conflict bundles `(rs, v)`
  let mut bundles : Array (Array (Array ObjectProperty × Nat)) := Array.replicate numNodes #[]
  let mut inBundles : Array (Array (Nat × Array ObjectProperty)) := Array.replicate numNodes #[]
  for u in [0:numNodes] do
    let rvs := rawByU[u]!
    let mut nonFunc : Array (Array ObjectProperty × Nat) := #[]
    let mut funcItems : Array (ObjectProperty × Nat × Array ObjectProperty) := #[]
    for (op, v) in rvs do
      let fs := funcSupsOf op
      if fs.isEmpty then
        nonFunc := nonFunc.push (#[op], v)
      else
        funcItems := funcItems.push (op, v, fs)
    let mut uBundles := nonFunc
    if !funcItems.isEmpty then
      let m := funcItems.size
      let mut used : Array Bool := Array.replicate m false
      for i in [0:m] do
        if used[i]! then continue
        used := used.set! i true
        let mut compIdxs : Array Nat := #[i]
        let mut compFuncs : Std.HashSet ObjectProperty := {}
        for f in funcItems[i]!.2.2 do compFuncs := compFuncs.insert f
        let mut grew := true
        while grew do
          grew := false
          for j in [0:m] do
            if !used[j]! then
              if funcItems[j]!.2.2.any (fun f => compFuncs.contains f) then
                used := used.set! j true
                compIdxs := compIdxs.push j
                for f in funcItems[j]!.2.2 do compFuncs := compFuncs.insert f
                grew := true
        let mut vBest := funcItems[i]!.2.1
        let mut bestSz := (ctxDerived[newToOld[vBest]!]!).size
        let mut roles : Array ObjectProperty := #[]
        for idx in compIdxs do
          let (op, v, _) := funcItems[idx]!
          if !roles.contains op then roles := roles.push op
          let sz := (ctxDerived[newToOld[v]!]!).size
          if sz > bestSz || (sz == bestSz && v > vBest) then
            vBest := v; bestSz := sz
        uBundles := uBundles.push (roles, vBest)
    bundles := bundles.set! u uBundles
    for (rs, v) in uBundles do
      if hitsAnyInvFuncLocal rs then
        inBundles := inBundles.modify v (·.push (u, rs))

  -- Populate `nodeClasses`, `clsNodes`, and singleton witnesses
  let mut nodeClasses : Array (Std.HashSet IRI) := Array.replicate numNodes {}
  let mut clsNodes : Std.HashMap IRI (Array Nat) := {}
  let mut witnessNode : Std.HashMap IRI Nat := {}
  for nid in [0:numNodes] do
    let h := newToOld[nid]!
    let mut clsSet : Std.HashSet IRI := {}
    for c in ctxDerived[h]! do
      if let some (.named iri) := norm.table.classes[c]? then
        if iri != thing && iri != nothing && !clsSet.contains iri then
          clsSet := clsSet.insert iri
          clsNodes := clsNodes.alter iri (fun o => some ((o.getD #[]).push nid))
    nodeClasses := nodeClasses.set! nid clsSet
    let ctx := cert.contexts[h]!
    if ctx.size == 1 then
      if let some (.named iri) := norm.table.classes[ctx[0]!]? then
        if iri != thing && iri != nothing then
          witnessNode := witnessNode.insert iri nid

  -- Self-loops from `ObjectHasSelf`
  let mut selfLoops : Array (Array ObjectProperty) := Array.replicate numNodes #[]
  for ax in o do
    let selfPairs : List (IRI × ObjectProperty) := match ax with
      | .subClassOf (.named c) (.objectSelf r) => [(c, r)]
      | .equivalentClasses [.named c, .objectSelf r]
      | .equivalentClasses [.objectSelf r, .named c] => [(c, r)]
      | _ => []
    for (c, r) in selfPairs do
      let iri := Profile.objPropIRI r
      if iri != topObjectProperty && iri != bottomObjectProperty then
        for u in clsNodes.getD c #[] do
          if !(selfLoops[u]!).contains r then
            selfLoops := selfLoops.modify u (·.push r)

  -- Build sorted `projOut` and `projIn` covering all bundles, functional reuses, and self-loops
  let mut projOutRaw : Array (Std.HashMap ObjectProperty (Array Nat)) := Array.replicate numNodes {}
  let mut projInRaw : Array (Std.HashMap ObjectProperty (Array Nat)) := Array.replicate numNodes {}
  let addProj := fun (r : ObjectProperty) (u v : Nat)
      (pOut pIn : Array (Std.HashMap ObjectProperty (Array Nat))) =>
    let pOut1 := pOut.modify u fun m => m.alter r (fun o => some ((o.getD #[]).push v))
    let pIn1 := pIn.modify v fun m => m.alter r (fun o => some ((o.getD #[]).push u))
    let rc := r.converse
    let pOut2 := pOut1.modify v fun m => m.alter rc (fun o => some ((o.getD #[]).push u))
    let pIn2 := pIn1.modify u fun m => m.alter rc (fun o => some ((o.getD #[]).push v))
    (pOut2, pIn2)

  let reusesParentLocal := fun (pRs cRs : Array ObjectProperty) =>
    pRs.any fun r1 =>
      ((rb.sups.getD r1.converse #[]).push r1.converse).any fun f =>
        funcSet.contains f && cRs.any (fun r2 => rb.hasSup r2 f)

  for u in [0:numNodes] do
    for (rs, v) in bundles[u]! do
      for r in rs do
        (projOutRaw, projInRaw) := addProj r u v projOutRaw projInRaw
    for (rs, _) in bundles[u]! do
      if hitsAnyFuncLocal rs then
        for (p, pRs) in inBundles[u]! do
          if reusesParentLocal pRs rs then
            for r in rs do
              (projOutRaw, projInRaw) := addProj r u p projOutRaw projInRaw
    for r in selfLoops[u]! do
      (projOutRaw, projInRaw) := addProj r u u projOutRaw projInRaw

  let mut projOut : Array (Std.HashMap ObjectProperty (Array Nat)) := Array.replicate numNodes {}
  let mut projIn : Array (Std.HashMap ObjectProperty (Array Nat)) := Array.replicate numNodes {}
  for u in [0:numNodes] do
    let mut om : Std.HashMap ObjectProperty (Array Nat) := {}
    for (r, vs) in (projOutRaw[u]!).toList do
      om := om.insert r (dedupSortNatU vs)
    projOut := projOut.set! u om
    let mut im : Std.HashMap ObjectProperty (Array Nat) := {}
    for (r, vs) in (projInRaw[u]!).toList do
      im := im.insert r (dedupSortNatU vs)
    projIn := projIn.set! u im

  return ({ numNodes := numNodes
            nodeClasses := nodeClasses
            clsNodes := clsNodes
            bundles := bundles
            selfLoops := selfLoops
            funcRoles := funcRoles
            funcRoleSet := funcSet
            rb := rb
            projOut := projOut
            projIn := projIn
            inBundles := inBundles },
          witnessNode)

end Sabrina.OWL2.HornCB

