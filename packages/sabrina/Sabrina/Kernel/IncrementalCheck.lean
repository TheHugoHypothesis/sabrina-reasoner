import Sabrina.Engines.Saturation.Horn.Canonical

/-!
# Incremental model checking (R.2)

A checked model `m` of `o` (the completion-graph cache) is extended many times by a few fresh
nodes and edges (merges, grafts, at-most extensions). `checkCBCanonicalModel` rechecks every
axiom on every node of each extension. `checkCBExtension o m g` rechecks class axioms only on
the region of `g` that can see a change:

* A node is *unchanged* when its classes and adjacency in `g` equal those in `m`. The test is
  `withPtrEq` (shared arrays pass at once) with an extensional fallback, so it is sound
  however `g` was built.
* An untrusted breadth-first pass labels each node with its distance from the changed nodes
  (capped at `d + 1`, `d` the nesting depth of the class axioms). The checker verifies the
  labels: changed and fresh nodes are at distance `0`, and every neighbour of a node within
  distance `d` is at most one step further.
* `eval_local`: the evaluator's value at a node whose neighbourhood up to the depth of the
  expression is unchanged is the same in `g` as in `m`. With the verified labels, every node
  outside the region has an unchanged neighbourhood up to depth `d` (`stable_outside`).

So class axioms hold outside the region because they hold in `m`, and they are checked inside
it. Role axioms and adjacency consistency are checked in full. Expressions must be decided by
the evaluator everywhere and avoid the universal and empty roles (`localExpr`); other axioms
are checked in full as well. `checkCBExtension_sound` gives the same guarantee as
`checkCBCanonicalModel_sound`, given that `m` passed the full check.
-/

namespace Sabrina.OWL2.FastCB

open Sabrina.OWL2
open Sabrina.OWL2.FastEL

/-! ### Local expressions -/

/-- A role other than the universal and the empty one. -/
def plainRole : ObjectProperty → Bool
  | .named p | .inverse p => p != topObjectProperty && p != bottomObjectProperty

/-- Expressions the evaluator decides at every node from the node's neighbourhood alone. -/
def localExpr : ClassExpr → Bool
  | .named _ => true
  | .complement c => localExpr c
  | .intersection a b => localExpr a && localExpr b
  | .union a b => localExpr a && localExpr b
  | .objectSome r f => plainRole r && localExpr f
  | .objectAll r f => plainRole r && localExpr f
  | .objectMin _ r f => plainRole r && localExpr f
  | .objectMax _ r f => plainRole r && localExpr f
  | .objectExact _ r f => plainRole r && localExpr f
  | .objectSelf r => plainRole r
  | _ => false

/-- Nesting depth of role restrictions. -/
def exprDepth : ClassExpr → Nat
  | .complement c => exprDepth c
  | .intersection a b => max (exprDepth a) (exprDepth b)
  | .union a b => max (exprDepth a) (exprDepth b)
  | .objectSome _ f => exprDepth f + 1
  | .objectAll _ f => exprDepth f + 1
  | .objectMin _ _ f => exprDepth f + 1
  | .objectMax _ _ f => exprDepth f + 1
  | .objectExact _ _ f => exprDepth f + 1
  | .objectSelf _ => 1
  | _ => 0

/-- Neighbours of `x` along a role. -/
def nbrs (m : CBCanonicalModel) : ObjectProperty → Nat → Array Nat
  | .named p, x => m.outNeighbors p x
  | .inverse p, x => m.inNeighbors p x

theorem neighbors?_plain (m : CBCanonicalModel) {r : ObjectProperty} (h : plainRole r = true)
    (x : Nat) : m.neighbors? r x = some (nbrs m r x) := by
  cases r with
  | named p =>
    simp only [plainRole, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp [CBCanonicalModel.neighbors?, nbrs, beq_iff_eq, h.1, h.2]
  | inverse p =>
    simp only [plainRole, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp [CBCanonicalModel.neighbors?, nbrs, beq_iff_eq, h.1, h.2]

/-- Node `x` has the same classes and adjacency in `g` as in `m`. -/
structure SameView (m g : CBCanonicalModel) (x : Nat) : Prop where
  cls : ∀ c, g.hasCls c x = m.hasCls c x
  out : ∀ p, g.outNeighbors p x = m.outNeighbors p x
  inn : ∀ p, g.inNeighbors p x = m.inNeighbors p x

/-- The neighbourhood of `x` up to depth `k` is unchanged: at depth `0` only the classes of
    `x` matter, deeper also its adjacency and its neighbours to one depth less. -/
def Stable (m g : CBCanonicalModel) : Nat → Nat → Prop
  | 0, x => ∀ c, g.hasCls c x = m.hasCls c x
  | k + 1, x => SameView m g x ∧ ∀ p,
      (∀ y ∈ (m.outNeighbors p x).toList, Stable m g k y) ∧
      (∀ y ∈ (m.inNeighbors p x).toList, Stable m g k y)

variable {m g : CBCanonicalModel}

theorem Stable.cls : ∀ {k x : Nat}, Stable m g k x → ∀ c, g.hasCls c x = m.hasCls c x
  | 0, _, h => h
  | _ + 1, _, h => h.1.cls

theorem nbrs_eq {x : Nat} (hv : SameView m g x) (r : ObjectProperty) :
    nbrs g r x = nbrs m r x := by
  cases r <;> simp [nbrs, hv.out, hv.inn]

theorem Stable.nbrs_stable {k x : Nat} (h : Stable m g (k + 1) x) (r : ObjectProperty) :
    ∀ y ∈ (nbrs m r x).toList, Stable m g k y := by
  cases r with
  | named p => exact (h.2 p).1
  | inverse p => exact (h.2 p).2

theorem hasObjEdge_self {x : Nat} (hv : SameView m g x) (r : ObjectProperty) :
    g.hasObjEdge r x x = m.hasObjEdge r x x := by
  cases r <;> simp [CBCanonicalModel.hasObjEdge, CBCanonicalModel.hasNamedEdge, hv.out]

theorem foldl_congr_mem {β : Type} (xs : Array Nat) (f h : β → Nat → β) (init : β)
    (hfh : ∀ a ∈ xs.toList, ∀ b, f b a = h b a) : xs.foldl f init = xs.foldl h init := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  generalize xs.toList = l at hfh
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [hfh a (by simp) init]
    exact ih _ (fun a' ha' b => hfh a' (by simp [ha']) b)

/-- Locality of the evaluator. -/
theorem eval_local :
    ∀ (e : ClassExpr), localExpr e = true → ∀ (k x : Nat), exprDepth e ≤ k → Stable m g k x →
      evalClassExpr g x e = evalClassExpr m x e := by
  intro e
  induction e
  case named c =>
    intro _ k x _ hs
    simp [evalClassExpr, hs.cls c]
  case complement c ih =>
    intro hl k x hd hs
    simp only [localExpr] at hl
    simp only [exprDepth] at hd
    simp only [evalClassExpr]
    rw [ih hl k x hd hs]
  case intersection a b iha ihb =>
    intro hl k x hd hs
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [exprDepth] at hd
    simp only [evalClassExpr]
    rw [iha hl.1 k x (by omega) hs, ihb hl.2 k x (by omega) hs]
  case union a b iha ihb =>
    intro hl k x hd hs
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [exprDepth] at hd
    simp only [evalClassExpr]
    rw [iha hl.1 k x (by omega) hs, ihb hl.2 k x (by omega) hs]
  case objectSelf r =>
    intro _ k x hd hs
    simp only [exprDepth] at hd
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [evalClassExpr]
    rw [hasObjEdge_self hs.1 r]
  case objectSome r f ih =>
    intro hl k x hd hs
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [exprDepth] at hd
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [evalClassExpr, neighbors?_plain g hl.1, neighbors?_plain m hl.1, nbrs_eq hs.1 r]
    apply foldl_congr_mem
    intro y hy acc
    simp only [ih hl.2 k' y (by omega) (hs.nbrs_stable r y hy)]
  case objectAll r f ih =>
    intro hl k x hd hs
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [exprDepth] at hd
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [evalClassExpr, neighbors?_plain g hl.1, neighbors?_plain m hl.1, nbrs_eq hs.1 r]
    apply foldl_congr_mem
    intro y hy acc
    simp only [ih hl.2 k' y (by omega) (hs.nbrs_stable r y hy)]
  case objectMin n r f ih =>
    intro hl k x hd hs
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [exprDepth] at hd
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [evalClassExpr, neighbors?_plain g hl.1, neighbors?_plain m hl.1, nbrs_eq hs.1 r,
      countOptArray]
    congr 1
    apply foldl_congr_mem
    intro y hy acc
    simp only [ih hl.2 k' y (by omega) (hs.nbrs_stable r y hy)]
  case objectMax n r f ih =>
    intro hl k x hd hs
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [exprDepth] at hd
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [evalClassExpr, neighbors?_plain g hl.1, neighbors?_plain m hl.1, nbrs_eq hs.1 r,
      countOptArray]
    congr 1
    apply foldl_congr_mem
    intro y hy acc
    simp only [ih hl.2 k' y (by omega) (hs.nbrs_stable r y hy)]
  case objectExact n r f ih =>
    intro hl k x hd hs
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [exprDepth] at hd
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [evalClassExpr, neighbors?_plain g hl.1, neighbors?_plain m hl.1, nbrs_eq hs.1 r,
      countOptArray]
    congr 1
    apply foldl_congr_mem
    intro y hy acc
    simp only [ih hl.2 k' y (by omega) (hs.nbrs_stable r y hy)]
  all_goals (intro hl; simp [localExpr] at hl)

theorem foldl_isSome {β : Type} (xs : Array Nat) (f : Option β → Nat → Option β) (init : Option β)
    (hf : ∀ a ∈ xs.toList, ∀ b, b.isSome → (f b a).isSome) (hi : init.isSome) :
    (xs.foldl f init).isSome := by
  rw [← Array.foldl_toList]
  generalize xs.toList = l at hf
  induction l generalizing init with
  | nil => exact hi
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih _ (hf a (by simp) init hi) (fun a' ha' b hb => hf a' (by simp [ha']) b hb)

/-- The evaluator decides local expressions at every node. -/
theorem eval_total (m : CBCanonicalModel) :
    ∀ (e : ClassExpr), localExpr e = true → ∀ x, (evalClassExpr m x e).isSome := by
  intro e
  induction e
  case named c => intro _ x; simp [evalClassExpr]
  case complement c ih =>
    intro hl x
    simp only [localExpr] at hl
    simp only [evalClassExpr, Option.isSome_map]
    exact ih hl x
  case intersection a b iha ihb =>
    intro hl x
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [evalClassExpr]
    have ha := iha hl.1 x
    cases h : evalClassExpr m x a with
    | none => rw [h] at ha; cases ha
    | some v => cases v <;> simp [ihb hl.2 x]
  case union a b iha ihb =>
    intro hl x
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [evalClassExpr]
    have ha := iha hl.1 x
    cases h : evalClassExpr m x a with
    | none => rw [h] at ha; cases ha
    | some v => cases v <;> simp [ihb hl.2 x]
  case objectSelf r => intro _ x; simp [evalClassExpr]
  case objectSome r f ih =>
    intro hl x
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [evalClassExpr, neighbors?_plain m hl.1]
    apply foldl_isSome _ _ _ _ (by simp)
    intro y _ b hb
    cases b with
    | none => cases hb
    | some v => cases v <;> simp [ih hl.2 y]
  case objectAll r f ih =>
    intro hl x
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [evalClassExpr, neighbors?_plain m hl.1]
    apply foldl_isSome _ _ _ _ (by simp)
    intro y _ b hb
    cases b with
    | none => cases hb
    | some v => cases v <;> simp [ih hl.2 y]
  case objectMin n r f ih =>
    intro hl x
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [evalClassExpr, neighbors?_plain m hl.1, countOptArray, Option.isSome_map]
    apply foldl_isSome _ _ _ _ (by simp)
    intro y _ b hb
    cases b with
    | none => cases hb
    | some c =>
      have := ih hl.2 y
      cases h : evalClassExpr m y f with
      | none => rw [h] at this; cases this
      | some v => cases v <;> simp
  case objectMax n r f ih =>
    intro hl x
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [evalClassExpr, neighbors?_plain m hl.1, countOptArray, Option.isSome_map]
    apply foldl_isSome _ _ _ _ (by simp)
    intro y _ b hb
    cases b with
    | none => cases hb
    | some c =>
      have := ih hl.2 y
      cases h : evalClassExpr m y f with
      | none => rw [h] at this; cases this
      | some v => cases v <;> simp
  case objectExact n r f ih =>
    intro hl x
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [evalClassExpr, neighbors?_plain m hl.1, countOptArray, Option.isSome_map]
    apply foldl_isSome _ _ _ _ (by simp)
    intro y _ b hb
    cases b with
    | none => cases hb
    | some c =>
      have := ih hl.2 y
      cases h : evalClassExpr m y f with
      | none => rw [h] at this; cases this
      | some v => cases v <;> simp
  all_goals (intro hl; simp [localExpr] at hl)

/-! ### Class axioms node by node -/

/-- The class expressions of a class axiom (`none` for other axioms). -/
def classAxiomExprs? : Axiom → Option (List ClassExpr)
  | .subClassOf a b => some [a, b]
  | .equivalentClasses cs => some cs
  | .disjointClasses cs => some cs
  | _ => none

/-- Whether the values of an axiom's expressions at one node satisfy it. -/
def axOKVals : Axiom → List (Option Bool) → Bool
  | .subClassOf _ _, [va, vb] =>
    match va with
    | some false => true
    | some true => vb == some true
    | none => false
  | .equivalentClasses _, [] => true
  | .equivalentClasses _, v0 :: rest => v0.isSome && rest.all (· == v0)
  | .disjointClasses _, vs => vs.all Option.isSome && decide ((vs.filter (· == some true)).length ≤ 1)
  | _, _ => false

/-- A class axiom at one node, checked by the evaluator. -/
def nodeOK (g : CBCanonicalModel) (ax : Axiom) (x : Nat) : Bool :=
  match classAxiomExprs? ax with
  | some es => axOKVals ax (es.map (evalClassExpr g x))
  | none => false

/-- A class axiom at one node, for a truth predicate `P` on class expressions. -/
def AxAt (P : ClassExpr → Prop) : Axiom → Prop
  | .subClassOf a b => P a → P b
  | .equivalentClasses cs => ∀ a ∈ cs, ∀ b ∈ cs, (P a ↔ P b)
  | .disjointClasses cs => cs.Pairwise fun a b => ¬ (P a ∧ P b)
  | _ => True

/-- Values that decide `P`. -/
def Decides (v : ClassExpr → Option Bool) (P : ClassExpr → Prop) (es : List ClassExpr) : Prop :=
  ∀ e ∈ es, ∃ b, v e = some b ∧ (b = true ↔ P e)

theorem filter_length_iff_pairwise (v : ClassExpr → Option Bool) (P : ClassExpr → Prop) :
    ∀ (cs : List ClassExpr), Decides v P cs →
      (((cs.map v).filter (· == some true)).length ≤ 1 ↔ cs.Pairwise fun a b => ¬ (P a ∧ P b)) := by
  intro cs
  induction cs with
  | nil => intro _; simp
  | cons c rest ih =>
    intro hd
    obtain ⟨bc, hvc, hbc⟩ := hd c (by simp)
    have hrest : Decides v P rest := fun e he => hd e (by simp [he])
    have hnone : ((rest.map v).filter (· == some true)).length = 0 ↔ ∀ e ∈ rest, ¬ P e := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      constructor
      · intro h e he hp
        obtain ⟨b, hb, hbP⟩ := hrest e he
        have := h (v e) (List.mem_map_of_mem he)
        rw [hb] at this
        simp [hbP.mpr hp] at this
      · intro h w hw
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
        obtain ⟨b, hb, hbP⟩ := hrest e he
        rw [hb]
        cases b
        · simp
        · exact absurd (hbP.mp rfl) (h e he)
    simp only [List.map_cons, List.filter_cons, List.pairwise_cons]
    cases bc
    · have hnc : ¬ P c := fun hp => Bool.false_ne_true (hbc.mpr hp)
      simp only [hvc]
      simp only [beq_iff_eq, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
      rw [ih hrest]
      exact ⟨fun h => ⟨fun _ _ hpc => hnc hpc.1, h⟩, fun h => h.2⟩
    · have hpc : P c := hbc.mp rfl
      simp only [hvc, beq_self_eq_true, ↓reduceIte, List.length_cons]
      constructor
      · intro hle
        have h0 : ((rest.map v).filter (· == some true)).length = 0 := by omega
        have hn := hnone.mp h0
        refine ⟨fun b hb hcb => hn b hb hcb.2, ?_⟩
        exact (ih hrest).mp (by omega)
      · intro ⟨h1, _⟩
        have := hnone.mpr (fun e he hpe => h1 e he ⟨hpc, hpe⟩)
        omega

theorem axOK_iff {ax : Axiom} {es : List ClassExpr} (hes : classAxiomExprs? ax = some es)
    (v : ClassExpr → Option Bool) (P : ClassExpr → Prop) (hv : Decides v P es) :
    axOKVals ax (es.map v) = true ↔ AxAt P ax := by
  cases ax <;> simp only [classAxiomExprs?, Option.some.injEq, reduceCtorEq] at hes
  case subClassOf a b =>
    subst hes
    obtain ⟨ba, hva, hba⟩ := hv a (by simp)
    obtain ⟨bb, hvb, hbb⟩ := hv b (by simp)
    simp only [List.map_cons, List.map_nil, axOKVals, AxAt, hva, hvb]
    cases ba <;> cases bb <;> simp_all
  case equivalentClasses cs =>
    subst hes
    cases cs with
    | nil => simp [axOKVals, AxAt]
    | cons c0 rest =>
      obtain ⟨b0, hv0, hb0⟩ := hv c0 (by simp)
      have hall : ∀ e ∈ c0 :: rest, ∃ b, v e = some b ∧ (b = true ↔ P e) := hv
      simp only [List.map_cons, axOKVals, hv0, Option.isSome_some, Bool.true_and, List.all_eq_true,
        List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, beq_iff_eq, AxAt]
      constructor
      · intro h
        have key : ∀ e ∈ c0 :: rest, (P e ↔ b0 = true) := by
          intro e he
          rcases List.mem_cons.mp he with rfl | hr
          · exact hb0.symm
          · obtain ⟨b, hb, hbP⟩ := hall e he
            have := h e hr
            rw [hb] at this
            cases this
            exact hbP.symm
        intro a ha b hb
        exact (key a ha).trans (key b hb).symm
      · intro h e he
        obtain ⟨b, hb, hbP⟩ := hall e (by simp [he])
        rw [hb]
        have hiff : (b = true) ↔ (b0 = true) :=
          hbP.trans ((h e (by simp [he]) c0 (by simp)).trans hb0.symm)
        cases b <;> cases b0 <;> simp_all
  case disjointClasses cs =>
    subst hes
    simp only [axOKVals, AxAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    rw [filter_length_iff_pairwise v P cs hv]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun w hw => ?_, h⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
      obtain ⟨b, hb, _⟩ := hv e he
      simp [hb]

theorem pairwise_forall {α β : Type} (R : β → α → α → Prop) :
    ∀ (cs : List α), (∀ x, cs.Pairwise (R x)) ↔ cs.Pairwise fun a b => ∀ x, R x a b := by
  intro cs
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.pairwise_cons]
    constructor
    · intro h
      exact ⟨fun b hb x => (h x).1 b hb, ih.mp fun x => (h x).2⟩
    · intro ⟨h1, h2⟩ x
      exact ⟨fun b hb => h1 b hb x, ih.mpr h2 x⟩

theorem axiomHolds_iff_AxAt {dm : DatatypeMap} (i : Interpretation dm) {ax : Axiom}
    {es : List ClassExpr} (hes : classAxiomExprs? ax = some es) :
    axiomHolds i ax ↔ ∀ x, AxAt (fun e => classHolds i x e) ax := by
  cases ax <;> simp only [classAxiomExprs?, reduceCtorEq] at hes
  case subClassOf a b => exact Iff.rfl
  case equivalentClasses cs =>
    exact ⟨fun h x a ha b hb => h a ha b hb x, fun h a ha b hb x => h x a ha b hb⟩
  case disjointClasses cs =>
    exact (pairwise_forall (fun x a b => ¬ (classHolds i x a ∧ classHolds i x b)) cs).symm

/-! ### Unchanged nodes -/

def sameSet (a b : Std.HashSet IRI) : Bool :=
  a.toList.all b.contains && b.toList.all a.contains

def sameAdj (a b : Std.HashMap IRI (Array Nat)) : Bool :=
  a.toList.all (fun e => b.getD e.1 #[] == e.2) && b.toList.all (fun e => a.getD e.1 #[] == e.2)

theorem sameSet_self (a : Std.HashSet IRI) : sameSet a a = true := by
  simp only [sameSet, Bool.and_self, List.all_eq_true]
  intro c hc
  exact Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp hc)

theorem getD_of_mem_toList {a : Std.HashMap IRI (Array Nat)} {e : IRI × Array Nat}
    (h : e ∈ a.toList) : a.getD e.1 #[] = e.2 := by
  rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.mem_toList_iff_getElem?_eq_some.mp h]
  rfl

theorem sameAdj_self (a : Std.HashMap IRI (Array Nat)) : sameAdj a a = true := by
  simp only [sameAdj, Bool.and_self, List.all_eq_true, beq_iff_eq]
  exact fun e he => getD_of_mem_toList he

theorem sameSet_contains {a b : Std.HashSet IRI} (h : sameSet a b = true) (c : IRI) :
    b.contains c = a.contains c := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true] at h
  cases ha : a.contains c <;> cases hb : b.contains c
  · rfl
  · have := h.2 c (Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr hb))
    rw [ha] at this; cases this
  · have := h.1 c (Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr ha))
    rw [hb] at this; cases this
  · rfl

theorem sameAdj_getD {a b : Std.HashMap IRI (Array Nat)} (h : sameAdj a b = true) (p : IRI) :
    b.getD p #[] = a.getD p #[] := by
  simp only [sameAdj, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  cases ha : a[p]? with
  | some ys =>
    have hm : (p, ys) ∈ a.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ha
    rw [h.1 _ hm, getD_of_mem_toList hm]
  | none =>
    cases hb : b[p]? with
    | some zs =>
      have hm : (p, zs) ∈ b.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hb
      have h2 := h.2 _ hm
      rw [getD_of_mem_toList hm, ← h2]
    | none =>
      rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getD_eq_getD_getElem?, ha, hb]

/-- Node `x` has the same classes and adjacency in `g` as in `m`. Shared arrays pass at once
    (`withPtrEq`); others are compared extensionally. -/
def unchangedAt (m g : CBCanonicalModel) (x : Nat) : Bool :=
  let a := m.nodeClasses.getD x {}
  let b := g.nodeClasses.getD x {}
  let ao := m.outAdj.getD x {}
  let bo := g.outAdj.getD x {}
  let ai := m.inAdj.getD x {}
  let bi := g.inAdj.getD x {}
  withPtrEq a b (fun _ => sameSet a b) (fun h => by rw [h]; exact sameSet_self b) &&
  withPtrEq ao bo (fun _ => sameAdj ao bo) (fun h => by rw [h]; exact sameAdj_self bo) &&
  withPtrEq ai bi (fun _ => sameAdj ai bi) (fun h => by rw [h]; exact sameAdj_self bi)

theorem sameView_of_unchanged {x : Nat} (h : unchangedAt m g x = true) : SameView m g x := by
  simp only [unchangedAt, withPtrEq, Bool.and_eq_true] at h
  obtain ⟨⟨hc, ho⟩, hi⟩ := h
  refine ⟨fun c => ?_, fun p => ?_, fun p => ?_⟩
  · simp only [CBCanonicalModel.hasCls]
    rw [sameSet_contains hc c]
  · simp only [CBCanonicalModel.outNeighbors]
    exact sameAdj_getD ho p
  · simp only [CBCanonicalModel.inNeighbors]
    exact sameAdj_getD hi p

/-! ### Region certificate -/

/-- Node `x` keeps its classes from `m` (pointer test, then extensional). -/
def clsUnchangedAt (m g : CBCanonicalModel) (x : Nat) : Bool :=
  let a := m.nodeClasses.getD x {}
  let b := g.nodeClasses.getD x {}
  withPtrEq a b (fun _ => sameSet a b) (fun h => by rw [h]; exact sameSet_self b)

theorem cls_of_clsUnchanged {x : Nat} (h : clsUnchangedAt m g x = true) :
    ∀ c, g.hasCls c x = m.hasCls c x := by
  simp only [clsUnchangedAt, withPtrEq] at h
  intro c
  simp only [CBCanonicalModel.hasCls]
  rw [sameSet_contains h c]

/-- Every neighbour of `y` (both directions) is at most one step further than `y`. -/
def neighborsOK (g : CBCanonicalModel) (dist : Array Nat) (y : Nat) : Bool :=
  let dy := dist.getD y 0
  (g.outAdj.getD y {}).toList.all (fun e => e.2.all fun z => decide (dist.getD z 0 ≤ dy + 1)) &&
  (g.inAdj.getD y {}).toList.all (fun e => e.2.all fun z => decide (dist.getD z 0 ≤ dy + 1))

/-- Level labels: nodes whose classes changed (and fresh nodes) at `0`; nodes whose adjacency
    changed at most `1`; and below `d`, neighbours at most one level further. A node above
    level `k` then has a neighbourhood unchanged up to depth `k`. -/
def regionValid (m g : CBCanonicalModel) (d : Nat) (dist : Array Nat) : Bool :=
  allRangeSeq (fun x => dist.getD x 0 == 0 || (decide (x < m.numNodes) && clsUnchangedAt m g x))
    0 g.numNodes &&
  allRangeSeq (fun x => decide (dist.getD x 0 ≤ 1) || unchangedAt m g x) 0 g.numNodes &&
  allRangeSeq (fun y => decide (d ≤ dist.getD y 0) || neighborsOK g dist y) 0 g.numNodes

/-- Untrusted level labels, capped at `d + 1`. -/
def regionDist (m g : CBCanonicalModel) (d : Nat) : Array Nat := Id.run do
  let n := g.numNodes
  let mut dist : Array Nat := Array.replicate n (d + 1)
  for x in [0:n] do
    if !(decide (x < m.numNodes) && clsUnchangedAt m g x) then dist := dist.set! x 0
    else if !unchangedAt m g x then dist := dist.set! x 1
  for k in [0:d] do
    for y in [0:n] do
      if dist.getD y 0 == k then
        for e in (g.outAdj.getD y {}).toList ++ (g.inAdj.getD y {}).toList do
          for z in e.2 do
            if z < n && dist.getD z 0 > k + 1 then dist := dist.set! z (k + 1)
  return dist

theorem mem_getD_toList {a : Std.HashMap IRI (Array Nat)} {p : IRI} {z : Nat}
    (h : z ∈ (a.getD p #[]).toList) : ∃ e ∈ a.toList, z ∈ e.2.toList := by
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  cases ha : a[p]? with
  | some ys =>
    rw [ha] at h
    exact ⟨(p, ys), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ha, h⟩
  | none => rw [ha] at h; simp at h

theorem neighborsOK_out {dist : Array Nat} {y z : Nat} (h : neighborsOK g dist y = true) (p : IRI)
    (hz : z ∈ (g.outNeighbors p y).toList) : dist.getD z 0 ≤ dist.getD y 0 + 1 := by
  simp only [neighborsOK, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨e, he, hze⟩ := mem_getD_toList hz
  exact h.1 e he z (by simpa using hze)

theorem neighborsOK_in {dist : Array Nat} {y z : Nat} (h : neighborsOK g dist y = true) (p : IRI)
    (hz : z ∈ (g.inNeighbors p y).toList) : dist.getD z 0 ≤ dist.getD y 0 + 1 := by
  simp only [neighborsOK, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨e, he, hze⟩ := mem_getD_toList hz
  exact h.2 e he z (by simpa using hze)

theorem lt_of_isStrictSortedLt {xs : Array Nat} {b y : Nat} (h : isStrictSortedLt xs b = true)
    (hy : y ∈ xs.toList) : y < b := by
  unfold isStrictSortedLt at h
  rw [allRangeSeq_iff] at h
  obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
  have hj' : j < xs.size := by simpa using hj
  have := h j (Nat.zero_le _) hj'
  rw [Array.getElem?_eq_getElem hj'] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  have : xs[j] = y := by simpa using hjy
  omega

theorem contains_of_mem {xs : Array Nat} {y : Nat} (h : y ∈ xs.toList) : xs.contains y = true :=
  Array.contains_iff_mem.mpr (Array.mem_def.mpr h)

theorem mem_of_contains {xs : Array Nat} {y : Nat} (h : xs.contains y = true) : y ∈ xs.toList :=
  Array.mem_def.mp (Array.contains_iff_mem.mp h)

/-- Nodes above level `j` (`j ≤ d`) have a neighbourhood unchanged up to depth `j`. -/
theorem stable_outside {w d : Nat} {dist : Array Nat} (hadj : checkAdjConsistent g w = true)
    (hreg : regionValid m g d dist = true) :
    ∀ j, j ≤ d → ∀ x, x < g.numNodes → j < dist.getD x 0 → Stable m g j x := by
  simp only [regionValid, Bool.and_eq_true, allRangeSeq_iff] at hreg
  obtain ⟨⟨h0, h1⟩, h2⟩ := hreg
  intro j
  induction j with
  | zero =>
    intro _ x hx hpos
    have := h0 x (Nat.zero_le _) hx
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with h | ⟨_, hu⟩
    · omega
    · exact cls_of_clsUnchanged hu
  | succ j ih =>
    intro hjd x hx hgt
    have hv : SameView m g x := by
      have := h1 x (Nat.zero_le _) hx
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with h | hu
      · omega
      · exact sameView_of_unchanged hu
    refine ⟨hv, fun p => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
    · rw [← hv.out p] at hy
      have hyn : y < g.numNodes := lt_of_isStrictSortedLt (adjConsistent_out_sorted hadj p hx) hy
      refine ih (by omega) y hyn (Nat.lt_of_not_le fun hle => ?_)
      have hok := h2 y (Nat.zero_le _) hyn
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
      rcases hok with hfar | hok
      · omega
      · have hxin : x ∈ (g.inNeighbors p y).toList :=
          mem_of_contains ((adjConsistent_in_iff hadj p hyn hx).mpr (contains_of_mem hy))
        have := neighborsOK_in hok p hxin
        omega
    · rw [← hv.inn p] at hy
      have hyn : y < g.numNodes := lt_of_isStrictSortedLt (adjConsistent_in_sorted hadj p hx) hy
      refine ih (by omega) y hyn (Nat.lt_of_not_le fun hle => ?_)
      have hok := h2 y (Nat.zero_le _) hyn
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
      rcases hok with hfar | hok
      · omega
      · have hxout : x ∈ (g.outNeighbors p y).toList :=
          mem_of_contains ((adjConsistent_in_iff hadj p hx hyn).mp (contains_of_mem hy))
        have := neighborsOK_out hok p hxout
        omega

theorem old_of_outside {d : Nat} {dist : Array Nat} (hreg : regionValid m g d dist = true)
    {x : Nat} (hx : x < g.numNodes) (hpos : 0 < dist.getD x 0) : x < m.numNodes := by
  simp only [regionValid, Bool.and_eq_true, allRangeSeq_iff] at hreg
  have := hreg.1.1 x (Nat.zero_le _) hx
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with h | ⟨h, _⟩
  · omega
  · exact h

/-! ### Guard index -/

/-- Named conjuncts of an expression: where one is absent, the expression is false. -/
def guardsOf : ClassExpr → List IRI
  | .named c => if c == thing || c == nothing then [] else [c]
  | .intersection a b => guardsOf a ++ guardsOf b
  | _ => []

theorem eval_false_of_guard (x : Nat) {k : IRI} (hk : (g.nodeClasses.getD x {}).contains k = false) :
    ∀ (e : ClassExpr), localExpr e = true → k ∈ guardsOf e → evalClassExpr g x e = some false := by
  intro e
  induction e
  case named c =>
    intro _ hm
    simp only [guardsOf] at hm
    by_cases hc : (c == thing || c == nothing) = true
    · simp [hc] at hm
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hm
      subst hm
      simp only [Bool.or_eq_true, not_or] at hc
      have h1 : (k == thing) = false := Bool.eq_false_iff.mpr hc.1
      have h2 : (k == nothing) = false := Bool.eq_false_iff.mpr hc.2
      simp only [evalClassExpr, CBCanonicalModel.hasCls, h1, h2, Bool.false_eq_true, ↓reduceIte, hk]
  case intersection a b iha ihb =>
    intro hl hm
    simp only [localExpr, Bool.and_eq_true] at hl
    simp only [guardsOf, List.mem_append] at hm
    simp only [evalClassExpr]
    rcases hm with ha | hb
    · rw [iha hl.1 ha]
    · have hs := eval_total g a hl.1 x
      cases h : evalClassExpr g x a with
      | none => rw [h] at hs; cases hs
      | some v => cases v <;> simp [ihb hl.2 hb]
  all_goals (intro _ hm; simp [guardsOf] at hm)

/-- One guard per expression, or `none` when some expression has none. -/
def exprKeys : List ClassExpr → Option (List IRI)
  | [] => some []
  | e :: es =>
    match (guardsOf e).head?, exprKeys es with
    | some k, some ks => some (k :: ks)
    | _, _ => none

theorem exprKeys_spec : ∀ (es : List ClassExpr) (ks : List IRI), exprKeys es = some ks →
    ∀ e ∈ es, ∃ k ∈ ks, k ∈ guardsOf e := by
  intro es
  induction es with
  | nil => intro _ _ e he; simp at he
  | cons e es ih =>
    intro ks h e' he'
    simp only [exprKeys] at h
    split at h
    · rename_i k ks' hk hks
      cases h
      rcases List.mem_cons.mp he' with rfl | hr
      · exact ⟨k, by simp, List.mem_of_mem_head? hk⟩
      · obtain ⟨k', hk', hg⟩ := ih ks' hks e' hr
        exact ⟨k', by simp [hk'], hg⟩
    · cases h

/-- Guard classes whose joint absence at a node makes a class axiom hold there. -/
def axKeys : Axiom → Option (List IRI)
  | .subClassOf a _ => (guardsOf a).head?.map ([·])
  | .equivalentClasses cs => exprKeys cs
  | .disjointClasses cs => exprKeys cs
  | _ => none

theorem nodeOK_of_keys_absent {ax : Axiom} {es : List ClassExpr} {ks : List IRI} {x : Nat}
    (hes : classAxiomExprs? ax = some es) (hloc : ∀ e ∈ es, localExpr e = true)
    (hks : axKeys ax = some ks) (habs : ∀ k ∈ ks, (g.nodeClasses.getD x {}).contains k = false) :
    nodeOK g ax x = true := by
  unfold nodeOK
  rw [hes]
  cases ax <;> simp only [classAxiomExprs?, Option.some.injEq, reduceCtorEq] at hes
  case subClassOf a b =>
    subst hes
    simp only [axKeys, Option.map_eq_some_iff] at hks
    obtain ⟨k, hk, rfl⟩ := hks
    have hfa := eval_false_of_guard x (habs k (by simp)) a (hloc a (by simp))
      (List.mem_of_mem_head? hk)
    simp [axOKVals, hfa]
  case equivalentClasses cs =>
    subst hes
    simp only [axKeys] at hks
    have hall : ∀ e ∈ cs, evalClassExpr g x e = some false := fun e he => by
      obtain ⟨k, hk, hg⟩ := exprKeys_spec cs ks hks e he
      exact eval_false_of_guard x (habs k hk) e (hloc e he) hg
    cases cs with
    | nil => simp [axOKVals]
    | cons c0 rest =>
      simp only [List.map_cons, axOKVals, hall c0 (by simp), Option.isSome_some, Bool.true_and,
        List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        beq_iff_eq]
      exact fun e he => hall e (by simp [he])
  case disjointClasses cs =>
    subst hes
    simp only [axKeys] at hks
    have hall : ∀ e ∈ cs, evalClassExpr g x e = some false := fun e he => by
      obtain ⟨k, hk, hg⟩ := exprKeys_spec cs ks hks e he
      exact eval_false_of_guard x (habs k hk) e (hloc e he) hg
    have hf : (cs.map (evalClassExpr g x)).filter (· == some true) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
      simp [hall e he]
    simp only [axOKVals, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hf,
      List.length_nil, Nat.zero_le, and_true]
    intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    simp [hall e he]

/-- Class axioms (as positions in the axiom array) by guard class, and the unguarded ones. -/
structure AxIndex where
  byKey : Std.HashMap IRI (Array Nat) := {}
  unguarded : Array Nat := #[]

/-- Untrusted: positions are pushed in ascending order, so buckets are sorted. -/
def buildAxIndex (axs : Array Axiom) : AxIndex := Id.run do
  let mut ix : AxIndex := {}
  for (ax, i) in axs.zipIdx do
    if (classAxiomExprs? ax).isSome then
      match axKeys ax with
      | some ks =>
        for k in ks.eraseDups do
          ix := { ix with byKey := ix.byKey.alter k (fun o => some ((o.getD #[]).push i)) }
      | none => ix := { ix with unguarded := ix.unguarded.push i }
  return ix

def axIndexValid (axs : Array Axiom) (ix : AxIndex) : Bool :=
  allRangeSeq (fun i => match axs[i]? with
    | some ax => match classAxiomExprs? ax with
      | none => true
      | some _ => match axKeys ax with
        | some ks => ks.all fun k => binSearchContains (ix.byKey.getD k #[]) i
        | none => binSearchContains ix.unguarded i
    | none => true) 0 axs.size

/-! ### Incremental adjacency consistency -/

/-- The per-node condition of `checkAdjConsistent`. -/
def adjNodeOk (m : CBCanonicalModel) (x : Nat) : Bool :=
  let clsOk := (m.nodeClasses.getD x {}).toList.all fun c =>
    binSearchContains (m.clsNodes.getD c #[]) x
  let outOk := (m.outAdj.getD x {}).toList.all fun (r, ys) =>
    isStrictSortedLt ys m.numNodes &&
    (ys.isEmpty || binSearchContains (m.roleOutNodes.getD r #[]) x) &&
    ys.all fun y => binSearchContains (m.inNeighbors r y) x
  let inOk := (m.inAdj.getD x {}).toList.all fun (r, ys) =>
    isStrictSortedLt ys m.numNodes &&
    (ys.isEmpty || binSearchContains (m.roleInNodes.getD r #[]) x) &&
    ys.all fun y => binSearchContains (m.outNeighbors r y) x
  clsOk && outOk && inOk

theorem checkAdjConsistent_iff (m : CBCanonicalModel) (w : Nat) :
    checkAdjConsistent m w = true ↔
      0 < m.numNodes ∧ m.outAdj.size = m.numNodes ∧ m.inAdj.size = m.numNodes ∧
      ∀ x, x < m.numNodes → adjNodeOk m x = true := by
  unfold checkAdjConsistent adjNodeOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allRangePar_iff, gt_iff_lt, and_assoc]

/-- Every element the old array is found in is found in the new one (with the checker's
    binary search). Equal arrays pass without the scan. -/
def grows (a b : Array Nat) : Bool :=
  withPtrEq a b (fun _ => a == b || a.all fun v => binSearchContains b v)
    (fun h => by subst h; simp)

theorem grows_spec {a b : Array Nat} (h : grows a b = true) {v : Nat}
    (hv : binSearchContains a v = true) : binSearchContains b v = true := by
  simp only [grows, withPtrEq, Bool.or_eq_true, beq_iff_eq, Array.all_eq_true'] at h
  rcases h with rfl | h
  · exact hv
  · exact h v (Array.mem_def.mpr (binSearchContains_mem hv))

/-- Every key's array grows from `a` to `b`. -/
def indexGrows (a b : Std.HashMap IRI (Array Nat)) : Bool :=
  withPtrEq a b (fun _ => a.toList.all fun e => grows e.2 (b.getD e.1 #[]))
    (fun h => by
      subst h
      simp only [List.all_eq_true]
      intro e he
      rw [getD_of_mem_toList he]
      simp [grows, withPtrEq])

theorem binSearchContains_empty (v : Nat) : binSearchContains #[] v = false :=
  Bool.eq_false_iff.mpr fun h => by simpa using binSearchContains_mem h

theorem indexGrows_spec {a b : Std.HashMap IRI (Array Nat)} (h : indexGrows a b = true)
    (k : IRI) {v : Nat} (hv : binSearchContains (a.getD k #[]) v = true) :
    binSearchContains (b.getD k #[]) v = true := by
  simp only [indexGrows, withPtrEq, List.all_eq_true] at h
  cases ha : a[k]? with
  | some arr =>
    have hm : (k, arr) ∈ a.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ha
    rw [getD_of_mem_toList hm] at hv
    exact grows_spec (h _ hm) hv
  | none =>
    rw [Std.HashMap.getD_eq_getD_getElem?, ha] at hv
    simp only [Option.getD_none, binSearchContains_empty] at hv
    cases hv

theorem isStrictSortedLt_mono {xs : Array Nat} {b b' : Nat} (h : isStrictSortedLt xs b = true)
    (hb : b ≤ b') : isStrictSortedLt xs b' = true := by
  unfold isStrictSortedLt at h ⊢
  rw [allRangeSeq_iff] at h ⊢
  intro j hj0 hj
  have := h j hj0 hj
  cases hx : xs[j]? with
  | none => rw [hx] at this; cases this
  | some v =>
    simp only [hx, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    exact ⟨by omega, this.2⟩

theorem isStrictSortedLt_empty (b : Nat) : isStrictSortedLt #[] b = true := by
  unfold isStrictSortedLt; rw [allRangeSeq_iff]; intro j _ hj; simp at hj

/-- A node's adjacency in `g` grows from `m` (or the node is new). -/
def adjGrowsAt (m g : CBCanonicalModel) (y : Nat) : Bool :=
  !decide (y < m.numNodes) ||
    (indexGrows (m.outAdj.getD y {}) (g.outAdj.getD y {}) &&
     indexGrows (m.inAdj.getD y {}) (g.inAdj.getD y {}))

/-- Adjacency consistency of an extension `g` of an adjacency-consistent `m`: changed nodes
    are checked in full; unchanged nodes keep their facts because every index and every
    changed node's lists only grow. -/
def adjExtValid (m g : CBCanonicalModel) : Bool :=
  decide (0 < g.numNodes) && g.outAdj.size == g.numNodes && g.inAdj.size == g.numNodes &&
  decide (m.numNodes ≤ g.numNodes) &&
  indexGrows m.clsNodes g.clsNodes && indexGrows m.roleOutNodes g.roleOutNodes &&
  indexGrows m.roleInNodes g.roleInNodes &&
  allRangeSeq (fun x => ((decide (x < m.numNodes) && unchangedAt m g x) || adjNodeOk g x) &&
    adjGrowsAt m g x) 0 g.numNodes

theorem mem_toList_of_getD {a : Std.HashMap IRI (Array Nat)} {r : IRI} {ys : Array Nat}
    (h : a.getD r #[] = ys) (hne : ys ≠ #[]) : (r, ys) ∈ a.toList := by
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  cases ha : a[r]? with
  | some arr =>
    rw [ha] at h
    simp only [Option.getD_some] at h
    subst h
    exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ha
  | none => rw [ha] at h; exact absurd h.symm hne

theorem checkAdjConsistent_of_ext {w w' : Nat} (hm : checkAdjConsistent m w = true)
    (h : adjExtValid m g = true) : checkAdjConsistent g w' = true := by
  rw [checkAdjConsistent_iff] at hm ⊢
  obtain ⟨_, _, _, hnodes⟩ := hm
  simp only [adjExtValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allRangeSeq_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hpos, hout⟩, hin⟩, hle⟩, hcls⟩, hro⟩, hri⟩, hall⟩ := h
  refine ⟨hpos, hout, hin, fun x hx => ?_⟩
  have hx' := hall x (Nat.zero_le _) hx
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hx'
  obtain ⟨hcase, _⟩ := hx'
  rcases hcase with ⟨hxm, hun⟩ | hok
  case inr => exact hok
  -- An unchanged node keeps its base facts.
  have hbase := hnodes x hxm
  simp only [unchangedAt, withPtrEq, Bool.and_eq_true] at hun
  obtain ⟨⟨hsc, hso⟩, hsi⟩ := hun
  -- Neighbour lists of `g` grow from `m` at every old node.
  have nbrIn : ∀ r y, y < m.numNodes → ∀ v, binSearchContains (m.inNeighbors r y) v = true →
      binSearchContains (g.inNeighbors r y) v = true := by
    intro r y hy v hv
    have := hall y (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, adjGrowsAt, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.not_lt] at this
    rcases this.2 with hge | ⟨_, hgi⟩
    · omega
    · exact indexGrows_spec hgi r hv
  have nbrOut : ∀ r y, y < m.numNodes → ∀ v, binSearchContains (m.outNeighbors r y) v = true →
      binSearchContains (g.outNeighbors r y) v = true := by
    intro r y hy v hv
    have := hall y (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, adjGrowsAt, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.not_lt] at this
    rcases this.2 with hge | ⟨hgo, _⟩
    · omega
    · exact indexGrows_spec hgo r hv
  simp only [adjNodeOk, Bool.and_eq_true, List.all_eq_true] at hbase ⊢
  obtain ⟨⟨hbc, hbo⟩, hbi⟩ := hbase
  refine ⟨⟨fun c hc => ?_, fun e he => ?_⟩, fun e he => ?_⟩
  · have hcm : c ∈ (m.nodeClasses.getD x {}).toList := by
      have hgc := Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp hc)
      rw [sameSet_contains hsc c] at hgc
      exact Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr hgc)
    exact indexGrows_spec hcls c (hbc c hcm)
  · obtain ⟨r, ys⟩ := e
    have hgys : (g.outAdj.getD x {}).getD r #[] = ys := getD_of_mem_toList he
    rw [sameAdj_getD hso r] at hgys
    by_cases hemp : ys = #[]
    · subst hemp
      simp [isStrictSortedLt_empty]
    · have := hbo (r, ys) (mem_toList_of_getD hgys hemp)
      simp only [Bool.and_eq_true, Bool.or_eq_true, Array.all_eq_true'] at this ⊢
      obtain ⟨⟨hs, hr⟩, hys⟩ := this
      refine ⟨⟨isStrictSortedLt_mono hs hle, hr.imp id (fun h => indexGrows_spec hro r h)⟩,
        fun y hy => nbrIn r y (lt_of_isStrictSortedLt hs (Array.mem_def.mp hy)) x (hys y hy)⟩
  · obtain ⟨r, ys⟩ := e
    have hgys : (g.inAdj.getD x {}).getD r #[] = ys := getD_of_mem_toList he
    rw [sameAdj_getD hsi r] at hgys
    by_cases hemp : ys = #[]
    · subst hemp
      simp [isStrictSortedLt_empty]
    · have := hbi (r, ys) (mem_toList_of_getD hgys hemp)
      simp only [Bool.and_eq_true, Bool.or_eq_true, Array.all_eq_true'] at this ⊢
      obtain ⟨⟨hs, hr⟩, hys⟩ := this
      refine ⟨⟨isStrictSortedLt_mono hs hle, hr.imp id (fun h => indexGrows_spec hri r h)⟩,
        fun y hy => nbrOut r y (lt_of_isStrictSortedLt hs (Array.mem_def.mp hy)) x (hys y hy)⟩

/-! ### The incremental checker -/

/-- Maximum nesting depth over the class axioms of `o`. -/
def classDepth (o : Ontology) : Nat :=
  o.foldl (fun acc ax => match classAxiomExprs? ax with
    | some es => es.foldl (fun a e => max a (exprDepth e)) acc
    | none => acc) 0

/-- Positions of the class axioms to check at node `x`: the unguarded ones and those indexed
    under a class of `x`. -/
def relevantAt (g : CBCanonicalModel) (ix : AxIndex) (x : Nat) : List Nat :=
  ix.unguarded.toList ++ (g.nodeClasses.getD x {}).toList.flatMap fun c => (ix.byKey.getD c #[]).toList

/-- Check an extension `g` of a checked model `m` of `o`: class axioms on the changed region
    only (and there only the axioms a node's classes can trigger), everything else in full.
    Sound when `m` passed `checkCBCanonicalModel` (`checkCBExtension_sound`). -/
def checkCBExtension (o : Ontology) (m g : CBCanonicalModel) (numWorkers : Nat := 8)
    (ix : AxIndex := buildAxIndex o.toArray) : Bool :=
  let axs := o.toArray
  let d := classDepth o
  let dist := regionDist m g d
  let region := (List.range g.numNodes).filter fun x => decide (dist.getD x 0 ≤ d)
  -- `numWorkers` is kept for the interface; every part is now proportional to the change.
  let _ := numWorkers
  adjExtValid m g && regionValid m g d dist && axIndexValid axs ix &&
  allRangeSeq (fun i => match axs[i]? with
    | some ax => match classAxiomExprs? ax with
      | some es => es.all fun e => localExpr e && decide (exprDepth e ≤ d)
      | none => checkCBAxiom g ax
    | none => true) 0 axs.size &&
  region.all fun x => (relevantAt g ix x).all fun i => match axs[i]? with
    | some ax => !(classAxiomExprs? ax).isSome || nodeOK g ax x
    | none => true

theorem checkCBExtension_sound {dm : DatatypeMap} {o : Ontology} {w w' : Nat} {ix : AxIndex}
    (hbase : checkCBCanonicalModel o m w = true) (hext : checkCBExtension o m g w' ix = true) :
    ∃ hne : 0 < g.numNodes, satisfies (g.toInterpretation dm hne) o := by
  obtain ⟨hneM, hsatM⟩ := checkCBCanonicalModel_sound (dm := dm) hbase
  have hadjM : checkAdjConsistent m w = true := by
    unfold checkCBCanonicalModel at hbase
    simp only [Bool.and_eq_true] at hbase
    exact hbase.1
  unfold checkCBExtension at hext
  simp only [Bool.and_eq_true, List.all_eq_true] at hext
  generalize classDepth o = d at hext
  generalize regionDist m g d = dist at hext
  obtain ⟨⟨⟨⟨hadjExt, hreg⟩, hixv⟩, haxs⟩, hregion⟩ := hext
  have hadjG : checkAdjConsistent g w' = true := checkAdjConsistent_of_ext hadjM hadjExt
  rw [allRangeSeq_iff] at haxs
  unfold axIndexValid at hixv
  rw [allRangeSeq_iff] at hixv
  have hne : 0 < g.numNodes := by
    unfold checkAdjConsistent at hadjG
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hadjG
    exact hadjG.1.1.1
  refine ⟨hne, fun ax hax => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hax
  have hi' : i < o.toArray.size := by simpa using hi
  have hget : o.toArray[i]? = some o[i] := by
    rw [Array.getElem?_eq_getElem hi']; rfl
  have h := haxs i (Nat.zero_le _) hi'
  have hv := hixv i (Nat.zero_le _) hi'
  cases hes : classAxiomExprs? o[i] with
  | none =>
    simp only [hget, hes] at h
    exact checkCBAxiom_sound hadjG hne h
  | some es =>
    simp only [hget, hes] at h hv
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    -- The axiom holds at every region node: checked when relevant, by its guards otherwise.
    have hnode : ∀ x, x < g.numNodes → dist.getD x 0 ≤ d → nodeOK g o[i] x = true := by
      intro x hx hxd
      have hall := hregion x (List.mem_filter.mpr ⟨List.mem_range.mpr hx, by simpa using hxd⟩)
      have checked : i ∈ relevantAt g ix x → nodeOK g o[i] x = true := fun hrel => by
        have := hall i hrel
        simpa [hget, hes] using this
      cases hk : axKeys o[i] with
      | none =>
        simp only [hk] at hv
        exact checked (List.mem_append_left _ (binSearchContains_mem hv))
      | some ks =>
        simp only [hk, List.all_eq_true] at hv
        by_cases hpres : ∃ k ∈ ks, (g.nodeClasses.getD x {}).contains k = true
        · obtain ⟨k, hk', hc⟩ := hpres
          apply checked
          apply List.mem_append_right
          exact List.mem_flatMap.mpr ⟨k, Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr hc),
            binSearchContains_mem (hv k hk')⟩
        · exact nodeOK_of_keys_absent hes (fun e he => (h e he).1) hk
            (fun k hk' => Bool.eq_false_iff.mpr fun hc => hpres ⟨k, hk', hc⟩)
    rw [axiomHolds_iff_AxAt _ hes]
    intro x
    have hvG : Decides (evalClassExpr g x.val) (fun e => classHolds (g.toInterpretation dm hne) x e) es := by
      intro e he
      have hs := eval_total g e (h e he).1 x.val
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨b, hb, evalClassExpr_iff dm hadjG hne e x b hb⟩
    by_cases hin : dist.getD x.val 0 ≤ d
    · have hok := hnode x.val x.isLt hin
      unfold nodeOK at hok
      rw [hes] at hok
      exact (axOK_iff hes _ _ hvG).mp hok
    · have hgt : d < dist.getD x.val 0 := Nat.lt_of_not_le hin
      have hst := stable_outside hadjG hreg d (Nat.le_refl d) x.val x.isLt hgt
      have hxm : x.val < m.numNodes := old_of_outside hreg x.isLt (by omega)
      let xm : Fin m.numNodes := ⟨x.val, hxm⟩
      have hvM : Decides (evalClassExpr m x.val) (fun e => classHolds (m.toInterpretation dm hneM) xm e) es := by
        intro e he
        have hs := eval_total m e (h e he).1 x.val
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
        exact ⟨b, hb, evalClassExpr_iff dm hadjM hneM e xm b hb⟩
      have hAxM := (axiomHolds_iff_AxAt _ hes).mp (hsatM o[i] hax) xm
      have hokM := (axOK_iff hes _ _ hvM).mpr hAxM
      have heq : es.map (evalClassExpr g x.val) = es.map (evalClassExpr m x.val) :=
        List.map_congr_left fun e he => eval_local e (h e he).1 d x.val (h e he).2 hst
      rw [← heq] at hokM
      exact (axOK_iff hes _ _ hvG).mp hokM

/-! ### Prepared checks: per-ontology work done once per graph -/

/-- The class-axiom locality condition of `checkCBExtension`, for every axiom position. -/
def classAxiomsLocal (o : Ontology) (d : Nat) : Bool :=
  let axs := o.toArray
  allRangeSeq (fun i => match axs[i]? with
    | some ax => match classAxiomExprs? ax with
      | some es => es.all fun e => localExpr e && decide (exprDepth e ≤ d)
      | none => true
    | none => true) 0 axs.size

/-- Per-ontology data for `checkCBExtension`, validated once per graph. -/
structure ExtPrep (o : Ontology) where
  ix : AxIndex
  depth : Nat
  fullAxioms : Array Axiom
  depthEq : depth = classDepth o
  ixValid : axIndexValid o.toArray ix = true
  classLocal : classAxiomsLocal o depth = true
  fullSpec : ∀ ax ∈ o, classAxiomExprs? ax = none → ax ∈ fullAxioms.toList

def ExtPrep.build (o : Ontology) : Option (ExtPrep o) :=
  let ix := buildAxIndex o.toArray
  let full := o.toArray.filter fun ax => (classAxiomExprs? ax).isNone
  if h1 : axIndexValid o.toArray ix = true then
    if h2 : classAxiomsLocal o (classDepth o) = true then
      some { ix, depth := classDepth o, fullAxioms := full, depthEq := rfl, ixValid := h1,
             classLocal := h2,
             fullSpec := fun ax hax hnone => by
               rw [Array.toList_filter, List.mem_filter]
               exact ⟨by simpa using hax, by simp [hnone]⟩ }
    else none
  else none

/-- `checkCBExtension` with the per-ontology parts taken from `prep`: each call costs time in
    proportion to the change and the non-class axioms. -/
def checkCBExtensionPrep {o : Ontology} (prep : ExtPrep o) (m g : CBCanonicalModel) : Bool :=
  let axs := o.toArray
  let d := prep.depth
  let dist := regionDist m g d
  let region := (List.range g.numNodes).filter fun x => decide (dist.getD x 0 ≤ d)
  adjExtValid m g && regionValid m g d dist && prep.fullAxioms.all (checkCBAxiom g) &&
  region.all fun x => (relevantAt g prep.ix x).all fun i => match axs[i]? with
    | some ax => !(classAxiomExprs? ax).isSome || nodeOK g ax x
    | none => true

theorem checkCBExtension_of_prep {o : Ontology} (prep : ExtPrep o) {w : Nat}
    (h : checkCBExtensionPrep prep m g = true) : checkCBExtension o m g w prep.ix = true := by
  have hd := prep.depthEq
  have hix := prep.ixValid
  have hloc := prep.classLocal
  unfold checkCBExtensionPrep at h
  unfold checkCBExtension
  rw [← hd]
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨hadj, hreg⟩, hfull⟩, hregion⟩ := h
  refine ⟨⟨⟨⟨hadj, hreg⟩, hix⟩, ?_⟩, hregion⟩
  unfold classAxiomsLocal at hloc
  rw [allRangeSeq_iff] at hloc ⊢
  intro i hi0 hi
  have hl := hloc i hi0 hi
  cases hget : o.toArray[i]? with
  | none => rfl
  | some ax =>
    rw [hget] at hl
    cases hes : classAxiomExprs? ax with
    | some es => simpa [hes] using hl
    | none =>
      simp only []
      have hmem : ax ∈ o := by
        have := Array.mem_of_getElem? hget
        simpa using this
      have hin := prep.fullSpec ax hmem hes
      simp only [Array.all_eq_true'] at hfull
      rw [hes]
      exact hfull ax (Array.mem_def.mpr hin)

theorem checkCBExtensionPrep_sound {dm : DatatypeMap} {o : Ontology} (prep : ExtPrep o) {w : Nat}
    (hbase : checkCBCanonicalModel o m w = true) (h : checkCBExtensionPrep prep m g = true) :
    ∃ hne : 0 < g.numNodes, satisfies (g.toInterpretation dm hne) o :=
  checkCBExtension_sound (w' := 1) hbase (checkCBExtension_of_prep prep h)

/-! ### Checked against an ontology, checked against its modules -/

/-- A model checked against `o` is checked against every `mod` whose axioms are in `o`: one
    global completion graph serves every locality module. -/
theorem checkCBCanonicalModel_subset {o mod : Ontology} {m : CBCanonicalModel} {w w' : Nat}
    (h : checkCBCanonicalModel o m w = true) (hsub : ∀ ax ∈ mod, ax ∈ o) :
    checkCBCanonicalModel mod m w' = true := by
  unfold checkCBCanonicalModel at h ⊢
  simp only [Bool.and_eq_true, allRangePar_iff] at h ⊢
  obtain ⟨hadj, hax⟩ := h
  refine ⟨by rw [checkAdjConsistent_workers_eq] at hadj ⊢; exact hadj, fun i hi => ?_⟩
  have hi' : i < mod.length := by simpa using hi
  have hget : mod.toArray[i]? = some mod[i] := by
    rw [Array.getElem?_eq_getElem hi]; rfl
  rw [hget]
  have hmem : mod[i] ∈ o := hsub _ (List.getElem_mem hi')
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  have hj' : j < o.toArray.size := by simpa using hj
  have := hax j hj'
  have hgetj : o.toArray[j]? = some o[j] := by
    rw [Array.getElem?_eq_getElem hj']; rfl
  rw [hgetj, hjeq] at this
  exact this

end Sabrina.OWL2.FastCB
