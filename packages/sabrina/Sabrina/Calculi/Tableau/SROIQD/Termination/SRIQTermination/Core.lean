import Sabrina.Calculi.Tableau.SROIQD.Termination.Unraveling

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedBranch

variable {b : BlockedBranch}

/-- A realizing assignment may identify nodes, subject to the explicit
inequalities imposed when it creates a set of number-restriction witnesses.
Blocking links impose no equality on the realizing assignment. -/
structure Realizes (b : BlockedBranch) (i : Interpretation datatypeMap)
    (env : b.Node → i.Object) : Prop where
  labels : ∀ x c, c ∈ b.labels x → holds i (env x) c
  edges : ∀ r x y, b.Edge r x y → holdsOriented i r (env x) (env y)
  guards : ∀ x g, g ∈ b.guardLabels x → g.Holds i (env x)
  unequal : ∀ x y, (x,y) ∈ b.unequal → env x ≠ env y

def Sat (b : BlockedBranch) (p : Problem) : Prop :=
  ∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ env, b.Realizes i env

def LabelsWithin (b : BlockedBranch) (p : Problem) : Prop :=
  ∀ x, b.labels x ⊆ clos p

def GuardsWithin (b : BlockedBranch) (rank : Rank) (p : Problem) : Prop :=
  ∀ x, b.guardLabels x ⊆ guards rank p

def conceptRoles : Concept → List IRI
  | .some r _ | .all r _ | .min _ r _ | .max _ r _ | .self r _ => [r.1]
  | _ => []

def roleNames (p : Problem) : List IRI :=
  ((clos p).flatMap conceptRoles ++ p.rules.flatMap (fun (r,s) => [r.1,s.1]) ++
    p.chains.flatMap (fun c => c.head :: c.bodyNames) ++ p.chars.reflexive ++
    p.chars.irreflexive ++ p.chars.asymmetric ++
    p.chars.disjoint.flatMap (fun (r,s) => [r.1,s.1])).eraseDups

def RolesWithin (b : BlockedBranch) (p : Problem) : Prop :=
  ∀ x, b.down x ⊆ roleNames p ∧ b.up x ⊆ roleNames p ∧ b.loops x ⊆ roleNames p

structure Within (b : BlockedBranch) (rank : Rank) (p : Problem) : Prop where
  labels : b.LabelsWithin p
  guards : b.GuardsWithin rank p
  roles : b.RolesWithin p

def initial (p : Problem) : BlockedBranch where
  size := 0
  parent _ := 0
  parent_lt := by intro x h; have hx := x.isLt; exact (h (Fin.ext (by omega))).elim
  labels _ := [p.root]
  guardLabels _ := []
  down _ := []
  up _ := []
  loops _ := []
  unequal := []
  unequal_siblings := by simp
  blockedBy _ := none

theorem initial_within (rank : Rank) (p : Problem) : (initial p).Within rank p := by
  refine ⟨?_,fun _ => List.nil_subset _,fun _ => ⟨List.nil_subset _,List.nil_subset _,List.nil_subset _⟩⟩
  intro x c h
  obtain rfl := List.mem_singleton.mp h
  exact seed_mem_clos (by simp [seeds])

theorem initial_sat_iff (p : Problem) : (initial p).Sat p ↔ p.Sat := by
  constructor
  · rintro ⟨i,hi,e,he⟩
    exact ⟨i,hi,e 0,he.labels 0 p.root (by simp [initial])⟩
  · rintro ⟨i,hi,x,hx⟩
    refine ⟨i,hi,fun _ => x,?_⟩
    constructor
    · intro y c h
      obtain rfl := List.mem_singleton.mp h
      exact hx
    · intro r y z he
      simp [Edge,Down,initial] at he
    · intro y g hg
      exact (List.not_mem_nil hg).elim
    · intro y z h
      exact (List.not_mem_nil h).elim

theorem orientation_flip (i : Interpretation datatypeMap) (r : OrientedRole)
    (x y : i.Object) : holdsOriented i (converse r) y x ↔ holdsOriented i r x y := by
  rcases r with ⟨r,_ | _⟩ <;> rfl

theorem realizes_clashFree {p : Problem} {i : Interpretation datatypeMap} {env : b.Node → i.Object}
    (hm : p.Models i) (he : b.Realizes i env) : b.BlockedClashFree p := by
  constructor
  · intro x h
    exact he.labels x .bottom h
  · intro x a hp hn
    exact he.labels x (.lit a false) hn (he.labels x (.lit a true) hp)
  · intro x h
    exact he.unequal x x h rfl
  · intro r hr x h
    exact hm.irreflexive r hr (env x) (he.edges (r,false) x x h)
  · intro r hr x y h h'
    exact hm.asymmetric r hr (env x) (env y)
      (he.edges (r,false) x y h) (he.edges (r,false) y x h')
  · intro q hq x y h
    exact hm.disjoint q hq (env x) (env y) ⟨he.edges q.1 x y h.1,he.edges q.2 x y h.2⟩
  · intro x r hl h
    exact he.labels x (.self r false) hl (he.edges r x x h)

theorem clash_refutes {p : Problem} (h : ¬ b.BlockedClashFree p) : ¬ b.Sat p := by
  rintro ⟨i,hm,env,he⟩
  exact h (realizes_clashFree hm he)

/-- The strict ancestors, starting at the parent and ending with the root. -/
def ancestors (b : BlockedBranch) (x : b.Node) : List b.Node :=
  if _h : x = 0 then [] else b.parent x :: b.ancestors (b.parent x)
termination_by x.val
decreasing_by exact b.parent_lt x _h

theorem mem_ancestors {x a : b.Node} : a ∈ b.ancestors x ↔ b.Anc a x := by
  rw [ancestors]
  split
  · rename_i hx
    subst x
    exact ⟨fun h => (List.not_mem_nil h).elim,fun h => (Nat.not_lt_zero _ h.lt).elim⟩
  · rename_i hx
    exact List.mem_cons.trans
      ((or_congr Iff.rfl (mem_ancestors (x := b.parent x))).trans
        (Anc.child_iff ⟨hx,rfl⟩).symm)
termination_by x.val
decreasing_by apply b.parent_lt; assumption

def depth (b : BlockedBranch) (x : b.Node) : Nat := (b.ancestors x).length

/-- The compact index set after pruning a subtree. Index order is inherited
from the source, so parent-before-child order survives compaction. -/
def retained (b : BlockedBranch) (drop : b.Node) : List b.Node :=
  (List.finRange (b.size+1)).filter (fun x => x != drop && !(b.ancestors x).contains drop)

theorem mem_retained {drop x : b.Node} :
    x ∈ b.retained drop ↔ x ≠ drop ∧ ¬ b.Anc drop x := by
  simp [retained,mem_ancestors]

/-- Extra inequalities belong to the search state. They record identifications
across levels without changing the sibling-only invariant of the unfolded
tree interface. -/
structure ConstrainedTree where
  tree : BlockedBranch
  extraUnequal : List (tree.Node × tree.Node)

def ConstrainedTree.Realizes (s : ConstrainedTree) (i : Interpretation datatypeMap)
    (env : s.tree.Node → i.Object) : Prop :=
  s.tree.Realizes i env ∧ ∀ x y, (x,y) ∈ s.extraUnequal → env x ≠ env y

def ConstrainedTree.Sat (s : ConstrainedTree) (p : Problem) : Prop :=
  ∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ env, s.Realizes i env

def ConstrainedTree.RecordedDistinct (s : ConstrainedTree) (x y : s.tree.Node) : Prop :=
  ((x,y) ∈ s.tree.unequal ∨ (x,y) ∈ s.extraUnequal) ∨
    ((y,x) ∈ s.tree.unequal ∨ (y,x) ∈ s.extraUnequal)

theorem ConstrainedTree.RecordedDistinct.symm {s : ConstrainedTree} {x y : s.tree.Node}
    (h : s.RecordedDistinct x y) : s.RecordedDistinct y x :=
  h.elim Or.inr Or.inl

/-- A lower-bound witness group whose distinctness is explicitly recorded.
Existing neighbors can satisfy a lower bound without supplying this stronger
invariant. A fresh group allocated by the generating rule supplies it. -/
def ConstrainedTree.ProtectedWitnesses (s : ConstrainedTree) (x : s.tree.Node)
    (r : OrientedRole) (c : Concept) (n : Nat) : Prop :=
  ∃ ys : List s.tree.Node, ys.length = n ∧ ys.Nodup ∧ ys.Pairwise s.RecordedDistinct ∧
    ∀ y ∈ ys, s.tree.Edge r x y ∧ c ∈ s.tree.labels y

abbrev KeepsVertex (b : BlockedBranch) (drop : Option b.Node) (x : b.Node) : Prop :=
  match drop with
  | none => True
  | some d => x ∈ b.retained d

/-- A transition preserves the incident witnesses of every surviving center
and preserves explicit inequalities between their images. -/
structure WitnessMap (s t : ConstrainedTree) (drop : Option s.tree.Node) where
  redirect : s.tree.Node → Option t.tree.Node
  root : redirect 0 = some 0
  center : ∀ x, KeepsVertex s.tree drop x → ∃ x', redirect x = some x'
  injectiveOnSurvivors : ∀ {x y : s.tree.Node} {z : t.tree.Node},
    KeepsVertex s.tree drop x → KeepsVertex s.tree drop y →
    redirect x = some z → redirect y = some z → x = y
  parent : ∀ {x y : s.tree.Node}, s.tree.Child x y → KeepsVertex s.tree drop y →
    KeepsVertex s.tree drop x ∧ ∀ {x' y' : t.tree.Node},
      redirect x = some x' → redirect y = some y' → t.tree.Child x' y'
  edge : ∀ {x : s.tree.Node} {x' : t.tree.Node}, KeepsVertex s.tree drop x →
    redirect x = some x' → ∀ r y, s.tree.Edge r x y →
      ∃ y', redirect y = some y' ∧ t.tree.Edge r x' y'
  label : ∀ {y : s.tree.Node} {y' : t.tree.Node}, redirect y = some y' →
    ∀ c ∈ s.tree.labels y, c ∈ t.tree.labels y'
  distinct : ∀ {y z : s.tree.Node} {y' z' : t.tree.Node},
    redirect y = some y' → redirect z = some z' → y ≠ z → s.RecordedDistinct y z →
      y' ≠ z' ∧ t.RecordedDistinct y' z'


abbrev MergeWitnessMap (s t : ConstrainedTree) (drop : s.tree.Node) :=
  WitnessMap s t (some drop)

def extensionWitnessMap {s t : ConstrainedTree} (f : s.tree.Node → t.tree.Node)
    (injective : ∀ {x y}, f x = f y → x = y)
    (root : f 0 = 0)
    (parents : ∀ {x y}, s.tree.Child x y → t.tree.Child (f x) (f y))
    (edges : ∀ {x y r}, s.tree.Edge r x y → t.tree.Edge r (f x) (f y))
    (labels : ∀ {x c}, c ∈ s.tree.labels x → c ∈ t.tree.labels (f x))
    (distinct : ∀ {x y}, s.RecordedDistinct x y → t.RecordedDistinct (f x) (f y)) :
    WitnessMap s t none where
  redirect x := some (f x)
  root := congrArg some root
  center x _ := ⟨f x,rfl⟩
  injectiveOnSurvivors _ _ hx hy := injective (Option.some.inj (hx.trans hy.symm))
  parent hc _ := ⟨trivial,fun hx hy => by cases hx; cases hy; exact parents hc⟩
  edge _ h r y he := by
    cases h
    exact ⟨f y,rfl,edges he⟩
  label h c hc := by
    cases h
    exact labels hc
  distinct hx hy ne h := by
    cases hx
    cases hy
    exact ⟨fun eq => ne (injective eq),distinct h⟩

structure ConstrainedTransition (rank : Rank) (p : Problem) (s : ConstrainedTree) where
  branches : List ConstrainedTree
  preserves : s.Sat p → ∃ t ∈ branches, t.Sat p
  within : s.tree.Within rank p → ∀ t ∈ branches, t.tree.Within rank p
  root : p.root ∈ s.tree.labels 0 → ∀ t ∈ branches, p.root ∈ t.tree.labels 0
  protects : ∀ t ∈ branches, ∃ drop, Nonempty (WitnessMap s t drop)

end BlockedBranch

/-- Branching preserves at least one realization and keeps every alternative
inside the finite alphabet whenever the source uses that alphabet. -/
structure BlockedTransition (rank : Rank) (p : Problem) (b : BlockedBranch) where
  branches : List BlockedBranch
  preserves : b.Sat p → ∃ next ∈ branches, next.Sat p
  within : b.Within rank p → ∀ next ∈ branches, next.Within rank p
  root : p.root ∈ b.labels 0 → ∀ next ∈ branches, p.root ∈ next.labels 0
  lift : ∀ xs : List (b.Node × b.Node), BlockedBranch.ConstrainedTransition rank p ⟨b,xs⟩

inductive BlockedRefutation (rank : Rank) (p : Problem) : BlockedBranch → Prop where
  | step {b} (t : BlockedTransition rank p b) :
      (∀ next ∈ t.branches, BlockedRefutation rank p next) → BlockedRefutation rank p b

theorem blockedRefutation_sound {rank : Rank} {p : Problem} {b : BlockedBranch}
    (h : BlockedRefutation rank p b) : ¬ b.Sat p := by
  induction h with
  | step t _ ih =>
    intro hb
    obtain ⟨next,hn,hs⟩ := t.preserves hb
    exact ih next hn hs

def BlockedTransition.close {rank : Rank} {p : Problem} {b : BlockedBranch}
    (h : ¬ b.BlockedClashFree p) : BlockedTransition rank p b where
  branches := []
  preserves := fun hb => (BlockedBranch.clash_refutes h hb).elim
  within := by simp
  root := by simp
  lift _ := ⟨[],fun ⟨i,hm,e,he⟩ => (BlockedBranch.clash_refutes h ⟨i,hm,e,he.1⟩).elim,
    by simp,by simp,by simp⟩

namespace BlockedBranch

variable {b : BlockedBranch}

def addOnce {α : Type} [DecidableEq α] (a : α) (xs : List α) : List α :=
  if a ∈ xs then xs else a :: xs

theorem mem_addOnce {α : Type} [DecidableEq α] {a c : α} {xs : List α} :
    c ∈ addOnce a xs ↔ c = a ∨ c ∈ xs := by
  unfold addOnce
  split
  · rename_i ha
    exact ⟨Or.inr, fun h => h.elim (· ▸ ha) id⟩
  · exact List.mem_cons

/-- Expanding a label or guard invalidates the cached blocking choices. -/
def addLabel (b : BlockedBranch) (x : b.Node) (c : Concept) : BlockedBranch :=
  { b with labels := fun y => if y = x then addOnce c (b.labels y) else b.labels y
           blockedBy := fun _ => none }

def addGuard (b : BlockedBranch) (x : b.Node) (g : Guard) : BlockedBranch :=
  { b with guardLabels := fun y => if y = x then addOnce g (b.guardLabels y) else b.guardLabels y
           blockedBy := fun _ => none }

theorem addLabel_mem {x y : b.Node} {c d : Concept} :
    d ∈ (b.addLabel x c).labels y ↔ (y = x ∧ d = c) ∨ d ∈ b.labels y := by
  by_cases hy : y = x <;> simp [addLabel,hy,mem_addOnce]

theorem addGuard_mem {x y : b.Node} {g k : Guard} :
    k ∈ (b.addGuard x g).guardLabels y ↔ (y = x ∧ k = g) ∨ k ∈ b.guardLabels y := by
  by_cases hy : y = x <;> simp [addGuard,hy,mem_addOnce]

theorem addLabel_within {p : Problem} {rank : Rank} {x : b.Node} {c : Concept}
    (hw : b.Within rank p) (hc : c ∈ clos p) : (b.addLabel x c).Within rank p := by
  refine ⟨?_,hw.guards,hw.roles⟩
  intro y d hd
  rcases addLabel_mem.mp hd with ⟨_,rfl⟩ | hd
  · exact hc
  · exact hw.labels y hd

theorem addGuard_within {p : Problem} {rank : Rank} {x : b.Node} {g : Guard}
    (hw : b.Within rank p) (hg : g ∈ guards rank p) : (b.addGuard x g).Within rank p := by
  refine ⟨hw.labels,?_,hw.roles⟩
  intro y k hk
  rcases addGuard_mem.mp hk with ⟨_,rfl⟩ | hk
  · exact hg
  · exact hw.guards y hk

theorem Realizes.addLabel_realizes {i : Interpretation datatypeMap} {env : b.Node → i.Object}
    (h : b.Realizes i env) {x : b.Node} {c : Concept} (hc : holds i (env x) c) :
    (b.addLabel x c).Realizes i env := by
  refine ⟨?_,h.edges,h.guards,h.unequal⟩
  intro y d hd
  rcases addLabel_mem.mp hd with ⟨ey,ed⟩ | hd
  · subst y; subst d; exact hc
  · exact h.labels y d hd

theorem Realizes.addGuard_realizes {i : Interpretation datatypeMap} {env : b.Node → i.Object}
    (h : b.Realizes i env) {x : b.Node} {g : Guard} (hg : g.Holds i (env x)) :
    (b.addGuard x g).Realizes i env := by
  refine ⟨h.labels,h.edges,?_,h.unequal⟩
  intro y k hk
  rcases addGuard_mem.mp hk with ⟨ey,ek⟩ | hk
  · subst y; subst k; exact hg
  · exact h.guards y k hk

/-- A deterministic rule adds a consequent valid in every realization. -/
def labelStep {p : Problem} {rank : Rank} (x : b.Node) (c : Concept) (hc : b.Within rank p → c ∈ clos p)
    (derive : ∀ (i : Interpretation datatypeMap) (env : b.Node → i.Object),
      p.Models i → b.Realizes i env → holds i (env x) c) : BlockedTransition rank p b where
  branches := [b.addLabel x c]
  preserves := by
    rintro ⟨i,hm,env,he⟩
    exact ⟨_,List.mem_singleton_self _,i,hm,env,he.addLabel_realizes (derive i env hm he)⟩
  within := by
    intro hw next hn
    obtain rfl := List.mem_singleton.mp hn
    exact addLabel_within hw (hc hw)
  root := by
    intro hr next hn
    obtain rfl := List.mem_singleton.mp hn
    exact addLabel_mem.mpr (.inr hr)
  lift xs := {
    branches := [⟨b.addLabel x c,xs⟩]
    preserves := by
      rintro ⟨i,hm,e,he,hn⟩
      exact ⟨_,List.mem_singleton_self _,i,hm,e,he.addLabel_realizes (derive i e hm he),hn⟩
    within := by
      intro hw next hn
      obtain rfl := List.mem_singleton.mp hn
      exact addLabel_within hw (hc hw)
    root := by
      intro hr next hn
      obtain rfl := List.mem_singleton.mp hn
      exact addLabel_mem.mpr (.inr hr)
    protects := by
      intro next hn
      obtain rfl := List.mem_singleton.mp hn
      exact ⟨none,⟨extensionWitnessMap id (fun h => h) rfl (fun h => h) (fun h => h)
        (fun h => addLabel_mem.mpr (.inr h)) (fun h => h)⟩⟩ }

def guardStep {p : Problem} {rank : Rank} (x : b.Node) (g : Guard)
    (hg : b.Within rank p → g ∈ guards rank p)
    (derive : ∀ (i : Interpretation datatypeMap) (env : b.Node → i.Object),
      p.Models i → b.Realizes i env → g.Holds i (env x)) : BlockedTransition rank p b where
  branches := [b.addGuard x g]
  preserves := by
    rintro ⟨i,hm,env,he⟩
    exact ⟨_,List.mem_singleton_self _,i,hm,env,he.addGuard_realizes (derive i env hm he)⟩
  within := by
    intro hw next hn
    obtain rfl := List.mem_singleton.mp hn
    exact addGuard_within hw (hg hw)
  root := by
    intro hr next hn
    obtain rfl := List.mem_singleton.mp hn
    exact hr
  lift xs := {
    branches := [⟨b.addGuard x g,xs⟩]
    preserves := by
      rintro ⟨i,hm,e,he,hn⟩
      exact ⟨_,List.mem_singleton_self _,i,hm,e,he.addGuard_realizes (derive i e hm he),hn⟩
    within := by
      intro hw next hn
      obtain rfl := List.mem_singleton.mp hn
      exact addGuard_within hw (hg hw)
    root := by
      intro hr next hn
      obtain rfl := List.mem_singleton.mp hn
      exact hr
    protects := by
      intro next hn
      obtain rfl := List.mem_singleton.mp hn
      exact ⟨none,⟨extensionWitnessMap id (fun h => h) rfl (fun h => h)
        (fun h => h) (fun h => h) (fun h => h)⟩⟩ }

/-- The two alternatives require only a semantic disjunction. -/
def splitStep {p : Problem} {rank : Rank} (x : b.Node) (c d : Concept)
    (hc : b.Within rank p → c ∈ clos p) (hd : b.Within rank p → d ∈ clos p)
    (derive : ∀ (i : Interpretation datatypeMap) (env : b.Node → i.Object),
      p.Models i → b.Realizes i env → holds i (env x) c ∨ holds i (env x) d) :
    BlockedTransition rank p b where
  branches := [b.addLabel x c,b.addLabel x d]
  preserves := by
    rintro ⟨i,hm,env,he⟩
    rcases derive i env hm he with h | h
    · exact ⟨b.addLabel x c,by simp,i,hm,env,he.addLabel_realizes h⟩
    · exact ⟨b.addLabel x d,by simp,i,hm,env,he.addLabel_realizes h⟩
  within := by
    intro hw next hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact addLabel_within hw (hc hw)
    · exact addLabel_within hw (hd hw)
  root := by
    intro hr next hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> exact addLabel_mem.mpr (.inr hr)
  lift xs := {
    branches := [⟨b.addLabel x c,xs⟩,⟨b.addLabel x d,xs⟩]
    preserves := by
      rintro ⟨i,hm,e,he,hn⟩
      rcases derive i e hm he with h | h
      · exact ⟨⟨b.addLabel x c,xs⟩,by simp,i,hm,e,he.addLabel_realizes h,hn⟩
      · exact ⟨⟨b.addLabel x d,xs⟩,by simp,i,hm,e,he.addLabel_realizes h,hn⟩
    within := by
      intro hw next hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact addLabel_within hw (hc hw)
      · obtain rfl := List.mem_singleton.mp hn
        exact addLabel_within hw (hd hw)
    root := by
      intro hr next hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl <;> exact addLabel_mem.mpr (.inr hr)
    protects := by
      intro next hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl <;> exact ⟨none,⟨extensionWitnessMap id (fun h => h) rfl
        (fun h => h) (fun h => h)
        (fun h => addLabel_mem.mpr (.inr h)) (fun h => h)⟩⟩ }

def expandConj {p : Problem} {rank : Rank} {x : b.Node} {c d : Concept}
    (hl : .conj c d ∈ b.labels x) (keepLeft : Bool) :
    BlockedTransition rank p b := by
  cases keepLeft
  · exact labelStep x d (hc := by
      intro hw; exact clos_operands (hw.labels x hl) (by simp [operands]))
      (fun _ _ _ he => (he.labels x (.conj c d) hl).2)
  · exact labelStep x c (hc := by
      intro hw; exact clos_operands (hw.labels x hl) (by simp [operands]))
      (fun _ _ _ he => (he.labels x (.conj c d) hl).1)


def expandDisj {p : Problem} {rank : Rank} {x : b.Node} {c d : Concept}
    (hl : .disj c d ∈ b.labels x) : BlockedTransition rank p b :=
  splitStep x c d (fun hw => clos_operands (hw.labels x hl) (by simp [operands]))
    (fun hw => clos_operands (hw.labels x hl) (by simp [operands]))
    (fun _ _ _ he => he.labels x _ hl)

def expandTBox {p : Problem} {rank : Rank} (x : b.Node) {q : Inclusion}
    (hq : q ∈ p.tbox) : BlockedTransition rank p b := by
  have hs : q.sub ∈ seeds p := by
    have hm : q.sub ∈ p.tbox.flatMap (fun a => [a.sub,a.sup]) :=
      List.mem_flatMap.mpr ⟨q,hq,by simp⟩
    simp [seeds,hm]
  have ht : q.sup ∈ seeds p := by
    have hm : q.sup ∈ p.tbox.flatMap (fun a => [a.sub,a.sup]) :=
      List.mem_flatMap.mpr ⟨q,hq,by simp⟩
    simp [seeds,hm]
  apply splitStep x q.sub.dual q.sup (fun _ => seed_dual_mem_clos hs)
    (fun _ => seed_mem_clos ht)
  intro i env hm _
  by_cases h : holds i (env x) q.sub
  · exact .inr (hm.tbox q hq (env x) h)
  · exact .inl ((holds_dual i (env x) q.sub).mpr h)

def expandMaxQual {p : Problem} {rank : Rank} {x : b.Node} (y : b.Node) {n : Nat}
    {r : OrientedRole} {c : Concept} (hl : .max n r c ∈ b.labels x) :
    BlockedTransition rank p b := by
  apply splitStep y c c.dual
    (fun hw => clos_operands (hw.labels x hl) (by simp [operands]))
    (fun hw => clos_operands (hw.labels x hl) (by simp [operands]))
  intro i env _ _
  by_cases h : holds i (env y) c
  · exact .inl h
  · exact .inr ((holds_dual i (env y) c).mpr h)

def expandAll {p : Problem} {rank : Rank} {x y : b.Node} {r : OrientedRole} {c : Concept}
    (hl : .all r c ∈ b.labels x) (hedge : b.Edge r x y) : BlockedTransition rank p b :=
  labelStep y c (fun hw => clos_operands (hw.labels x hl) (by simp [operands]))
    (fun _ _ _ hr => hr.labels _ _ hl _ (hr.edges _ _ _ hedge))

def startGuard {p : Problem} {rank : Rank} (hi : p.SRIQInput rank) {x : b.Node}
    {r : OrientedRole} {c : Concept} (hl : .all r c ∈ b.labels x) : BlockedTransition rank p b :=
  guardStep x ⟨roleLanguage rank p r,c⟩ (fun hw => initial_guard_mem (hw.labels x hl))
    (fun _ _ hm he => initial_guard_sound hi.regular hm (he.labels _ _ hl))

def advanceGuard {p : Problem} {rank : Rank} {x y : b.Node} {r : OrientedRole}
    {g k : Guard} (hg : g ∈ b.guardLabels x) (he : b.Edge r x y) (hk : k ∈ g.advance r) :
    BlockedTransition rank p b :=
  guardStep y k (fun hw => guards_closed (hw.guards x hg) r hk)
    (fun _ _ _ hr => guard_step_sound (hr.guards _ _ hg) (hr.edges _ _ _ he) hk)

def acceptGuard {p : Problem} {rank : Rank} {x : b.Node} {g : Guard}
    (hg : g ∈ b.guardLabels x) (ha : g.state.nullable = true) : BlockedTransition rank p b :=
  labelStep x g.filler (fun hw => guard_filler_mem (hw.guards x hg))
    (fun _ _ _ hr => guard_accept_sound (hr.guards _ _ hg) ha)


private def sameMembers {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all (ys.contains ·) && ys.all (xs.contains ·)

private theorem sameMembers_iff {α : Type} [DecidableEq α] {xs ys : List α} :
    sameMembers xs ys = true ↔ ∀ x, x ∈ xs ↔ x ∈ ys := by
  simp only [sameMembers,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun ⟨a,b⟩ x => ⟨a x,b x⟩,fun h => ⟨fun x => (h x).mp,fun x => (h x).mpr⟩⟩

def comparePair (b : BlockedBranch) (x y : b.Node) : Bool :=
  sameMembers (b.labels (b.parent x)) (b.labels (b.parent y)) &&
    sameMembers (b.labels x) (b.labels y) &&
    sameMembers (b.guardLabels (b.parent x)) (b.guardLabels (b.parent y)) &&
    sameMembers (b.guardLabels x) (b.guardLabels y) &&
    sameMembers (b.down x) (b.down y) && sameMembers (b.up x) (b.up y)

theorem comparePair_iff {x y : b.Node} : b.comparePair x y = true ↔ b.PairMatch x y := by
  simp only [comparePair,Bool.and_eq_true,sameMembers_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,c⟩,d⟩,e⟩,f⟩,g⟩
    refine ⟨a,c,d,e,?_⟩
    rintro ⟨r,_ | _⟩
    · exact f r
    · exact g r
  · intro h
    exact ⟨⟨⟨⟨⟨h.parentLabels,h.labels⟩,h.parentGuards⟩,h.guards⟩,
      fun r => h.roles (r,false)⟩,fun r => h.roles (r,true)⟩

private def candidate (b : BlockedBranch) (x : b.Node) : Option b.Node :=
  (b.ancestors x).find? (fun a => a != 0 && b.comparePair x a)

private theorem candidate_some {x a : b.Node} (h : b.candidate x = some a) :
    b.Anc a x ∧ a ≠ 0 ∧ b.PairMatch x a := by
  have hc : (a != 0 && b.comparePair x a) = true := List.find?_some (p := fun n => n != 0 && b.comparePair x n) h
  simp only [Bool.and_eq_true,bne_iff_ne,comparePair_iff] at hc
  exact ⟨mem_ancestors.mp (List.mem_of_find?_eq_some h),hc⟩

private theorem candidate_none {x a : b.Node} (h : b.candidate x = none) (ha : b.Anc a x)
    (hn : a ≠ 0) : ¬ b.PairMatch x a := by
  have ht := List.find?_eq_none.mp h a (mem_ancestors.mpr ha)
  intro hm
  simp [hn,comparePair_iff.mpr hm] at ht

private def hasCandidate (b : BlockedBranch) (x : b.Node) : Bool :=
  (b.candidate x).isSome

private def hasEarlier (b : BlockedBranch) (x : b.Node) : Bool :=
  (b.ancestors x).any b.hasCandidate

private theorem earlier_iff {x : b.Node} :
    b.hasEarlier x = true ↔ ∃ a, b.Anc a x ∧ b.hasCandidate a = true := by
  simp only [hasEarlier,List.any_eq_true,mem_ancestors]

private theorem earlier_false {x : b.Node} (h : b.hasEarlier x = false) {a : b.Node}
    (ha : b.Anc a x) : b.candidate a = none := by
  cases e : b.candidate a with
  | none => rfl
  | some y =>
    have ht := earlier_iff.mpr ⟨a,ha,by simp [hasCandidate,e]⟩
    rw [h] at ht
    contradiction

/-- An actual blocking pointer is installed at the first repetition on a
root path. Nodes beyond it are indirectly blocked. -/
def reblock (b : BlockedBranch) : BlockedBranch :=
  { b with blockedBy := fun x => if b.hasEarlier x then none else b.candidate x }

theorem reblock_sat_iff (p : Problem) : b.reblock.Sat p ↔ b.Sat p :=
  ⟨fun ⟨i,hm,env,he⟩ => ⟨i,hm,env,he.labels,he.edges,he.guards,he.unequal⟩,
   fun ⟨i,hm,env,he⟩ => ⟨i,hm,env,he.labels,he.edges,he.guards,he.unequal⟩⟩

theorem reblock_within {p : Problem} {rank : Rank} (h : b.Within rank p) :
    b.reblock.Within rank p := ⟨h.labels,h.guards,h.roles⟩

private theorem anc_from_reblock {x a : b.Node} (h : b.reblock.Anc a x) : b.Anc a x :=
  match h with
  | .parent hc => .parent hc
  | .step ha hc => .step (anc_from_reblock ha) hc
termination_by structural h

private theorem anc_to_reblock {x a : b.Node} (h : b.Anc a x) : b.reblock.Anc a x :=
  match h with
  | .parent hc => .parent hc
  | .step ha hc => .step (anc_to_reblock ha) hc
termination_by structural h

theorem same_anc_reblock {x a : b.Node} : b.reblock.Anc a x ↔ b.Anc a x :=
  ⟨anc_from_reblock,anc_to_reblock⟩

theorem reblock_valid (b : BlockedBranch) : b.reblock.BlockingValid := by
  constructor
  intro x y he
  change (if b.hasEarlier x then none else b.candidate x) = some y at he
  cases hb : b.hasEarlier x with
  | true => simp [hb] at he
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at he
    have ⟨ha,hn,hm⟩ := candidate_some he
    have noAt (a : b.Node) (ha : b.Anc a x) : b.reblock.blockedBy a = none := by
      change (if b.hasEarlier a then none else b.candidate a) = none
      simp [earlier_false hb ha]
    have noAnc (a : b.Node) (h : ∀ z, b.Anc z a → b.Anc z x) :
        ¬ b.reblock.IndirectlyBlocked a := by
      rintro ⟨z,hz,hb⟩
      simp [DirectlyBlocked,noAt z (h z (same_anc_reblock.mp hz))] at hb
    refine ⟨same_anc_reblock.mpr ha,hn,⟨noAt y ha,noAnc y (fun _ hz => hz.trans ha)⟩,
      noAnc x (fun _ hz => hz),?_⟩
    exact ⟨hm.parentLabels,hm.labels,hm.parentGuards,hm.guards,hm.roles⟩

private theorem candidate_exists_front {x : b.Node}
    (h : b.hasCandidate x = true) :
    ∃ a, (a = x ∨ b.Anc a x) ∧ b.reblock.DirectlyBlocked a := by
  cases he : b.hasEarlier x with
  | false => exact ⟨x,.inl rfl,by simpa [DirectlyBlocked,reblock,he,hasCandidate] using h⟩
  | true =>
    obtain ⟨a,ha,hh⟩ := earlier_iff.mp he
    obtain ⟨z,hz,hd⟩ := candidate_exists_front hh
    exact ⟨z,.inr (hz.elim (· ▸ ha) (·.trans ha)),hd⟩
termination_by x.val
decreasing_by exact ha.lt

theorem unblocked_avoids_pair {x a : b.Node} (hu : b.reblock.Unblocked x) (ha : b.Anc a x)
    (hn : a ≠ 0) : ¬ b.PairMatch x a := by
  cases h : b.candidate x with
  | none => exact candidate_none h ha hn
  | some z =>
    obtain ⟨y,hy,hd⟩ := candidate_exists_front (x := x) (by simp [hasCandidate,h])
    rcases hy with rfl | hy
    · simp [DirectlyBlocked,hu.1] at hd
    · exact (hu.2 ⟨y,same_anc_reblock.mpr hy,hd⟩).elim

theorem unblocked_ancestor {x a : b.Node} (hx : b.Unblocked x) (ha : b.Anc a x) :
    b.Unblocked a := by
  constructor
  · cases h : b.blockedBy a with
    | none => rfl
    | some y => exact (hx.2 ⟨a,ha,by simp [DirectlyBlocked,h]⟩).elim
  · rintro ⟨z,hz,hb⟩
    exact hx.2 ⟨z,hz.trans ha,hb⟩


private inductive PairToken where
  | parent (label : Concept ⊕ Guard)
  | child (label : Concept ⊕ Guard)
  | down (role : IRI)
  | up (role : IRI)
  deriving DecidableEq

private def pairAlphabet (rank : Rank) (p : Problem) : List PairToken :=
  (alphabet rank p).map .parent ++ (alphabet rank p).map .child ++
    (roleNames p).map .down ++ (roleNames p).map .up

private def observed (b : BlockedBranch) (x : b.Node) : PairToken → Bool
  | .parent (.inl c) => (b.labels (b.parent x)).contains c
  | .parent (.inr g) => (b.guardLabels (b.parent x)).contains g
  | .child (.inl c) => (b.labels x).contains c
  | .child (.inr g) => (b.guardLabels x).contains g
  | .down r => (b.down x).contains r
  | .up r => (b.up x).contains r

private def signature (b : BlockedBranch) (rank : Rank) (p : Problem) (x : b.Node) : List PairToken :=
  (pairAlphabet rank p).filter (b.observed x)

private theorem observed_in_alphabet {rank : Rank} {p : Problem} (hw : b.Within rank p)
    {x : b.Node} {t : PairToken} (h : b.observed x t = true) : t ∈ pairAlphabet rank p := by
  cases t with
  | parent label =>
    apply List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ?_)))
    cases label with
    | inl c => exact List.mem_append_left _ (List.mem_map_of_mem (hw.labels _ (List.contains_iff_mem.mp h)))
    | inr g => exact List.mem_append_right _ (List.mem_map_of_mem (hw.guards _ (List.contains_iff_mem.mp h)))
  | child label =>
    apply List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ?_)))
    cases label with
    | inl c => exact List.mem_append_left _ (List.mem_map_of_mem (hw.labels _ (List.contains_iff_mem.mp h)))
    | inr g => exact List.mem_append_right _ (List.mem_map_of_mem (hw.guards _ (List.contains_iff_mem.mp h)))
  | down r =>
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem ((hw.roles x).1 (List.contains_iff_mem.mp h))))
  | up r =>
    exact List.mem_append_right _ (List.mem_map_of_mem ((hw.roles x).2.1 (List.contains_iff_mem.mp h)))

private theorem signature_iff {rank : Rank} {p : Problem} (hw : b.Within rank p)
    {x : b.Node} {t : PairToken} :
    t ∈ b.signature rank p x ↔ b.observed x t = true :=
  ⟨fun h => (List.mem_filter.mp h).2,fun h => List.mem_filter.mpr ⟨observed_in_alphabet hw h,h⟩⟩

private theorem signature_eq_match {rank : Rank} {p : Problem} (hw : b.Within rank p)
    {x y : b.Node} (he : b.signature rank p x = b.signature rank p y) : b.PairMatch x y := by
  have matchAt (t : PairToken) : b.observed x t = true ↔ b.observed y t = true :=
    (signature_iff hw).symm.trans (he ▸ signature_iff hw)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c; simpa only [observed,List.contains_iff_mem] using matchAt (.parent (.inl c))
  · intro c; simpa only [observed,List.contains_iff_mem] using matchAt (.child (.inl c))
  · intro g; simpa only [observed,List.contains_iff_mem] using matchAt (.parent (.inr g))
  · intro g; simpa only [observed,List.contains_iff_mem] using matchAt (.child (.inr g))
  · rintro ⟨r,_ | _⟩
    · change r ∈ b.down x ↔ r ∈ b.down y
      simpa only [observed,List.contains_iff_mem] using matchAt (.down r)
    · change r ∈ b.up x ↔ r ∈ b.up y
      simpa only [observed,List.contains_iff_mem] using matchAt (.up r)

/-- Root-to-node depth counts incoming edges. Only nonroot nodes have a
pairwise blocking signature, hence the root is omitted from this list. -/
private def nonrootPath (b : BlockedBranch) (x : b.Node) : List b.Node :=
  if _h : x = 0 then [] else x :: b.nonrootPath (b.parent x)
termination_by x.val
decreasing_by exact b.parent_lt x _h

private theorem nonroot_length (x : b.Node) : (b.nonrootPath x).length = b.depth x := by
  rw [nonrootPath,depth,ancestors]
  split
  · simp_all
  · rename_i hx
    simp only [List.length_cons]
    exact congrArg Nat.succ (nonroot_length (b.parent x))
termination_by x.val
decreasing_by apply b.parent_lt; assumption

private theorem mem_nonrootPath {x a : b.Node} (h : a ∈ b.nonrootPath x) :
    a ≠ 0 ∧ (a = x ∨ b.Anc a x) := by
  rw [nonrootPath] at h
  split at h
  · exact (List.not_mem_nil h).elim
  · rename_i hx
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hx,.inl rfl⟩
    · have ⟨hn,ha⟩ := mem_nonrootPath h
      exact ⟨hn,.inr ((Anc.child_iff ⟨hx,rfl⟩).mpr ha)⟩
termination_by x.val
decreasing_by apply b.parent_lt; assumption

private theorem distinct_signatures {rank : Rank} {p : Problem} (hw : b.Within rank p)
    (x : b.Node) (hu : b.reblock.Unblocked x) :
    ((b.nonrootPath x).map (b.signature rank p)).Nodup := by
  rw [nonrootPath]
  split
  · simp
  · rename_i hx
    simp only [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := List.mem_map.mp h
      have ⟨hyn,hyp⟩ := mem_nonrootPath hy
      have hanc : b.Anc y x := (Anc.child_iff ⟨hx,rfl⟩).mpr hyp
      exact unblocked_avoids_pair hu hanc hyn (signature_eq_match hw he.symm)
    · exact distinct_signatures hw (b.parent x)
        (unblocked_ancestor hu (anc_to_reblock (.parent ⟨hx,rfl⟩)))
termination_by x.val
decreasing_by apply b.parent_lt; assumption

/-- Two mixed vertex labels and two directed role sets determine one pairwise
signature. The bound counts all subsets of their tagged alphabet. -/
def maxDepth (rank : Rank) (p : Problem) : Nat :=
  2 ^ (2 * (alphabet rank p).length + 2 * (roleNames p).length)

theorem unblocked_depth_le {rank : Rank} {p : Problem} (hw : b.Within rank p)
    {x : b.Node} (hu : b.reblock.Unblocked x) : b.depth x ≤ maxDepth rank p := by
  have hsubset : (b.nonrootPath x).map (b.signature rank p) ⊆ subsets (pairAlphabet rank p) := by
    intro row hm
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hm
    exact filter_mem_subsets _ _
  have hle := (distinct_signatures hw x hu).length_le_of_subset hsubset
  rw [List.length_map,nonroot_length,subsets_length] at hle
  have sizes : (pairAlphabet rank p).length =
      2 * (alphabet rank p).length + 2 * (roleNames p).length := by
    simp only [pairAlphabet,List.length_append,List.length_map]
    omega
  rwa [sizes] at hle

theorem blocked_of_depth_gt {rank : Rank} {p : Problem} (hw : b.Within rank p)
    {x : b.Node} (h : maxDepth rank p < b.depth x) :
    b.reblock.DirectlyBlocked x ∨ b.reblock.IndirectlyBlocked x := by
  by_cases hi : b.reblock.IndirectlyBlocked x
  · exact .inr hi
  · cases he : b.reblock.blockedBy x with
    | none => exact (Nat.not_lt_of_ge (unblocked_depth_le hw ⟨he,hi⟩) h).elim
    | some y => exact .inl (by simp [DirectlyBlocked,he])


private abbrev Extended (b : BlockedBranch) (n : Nat) := Fin (b.size + n + 1)

def oldNode (n : Nat) (x : b.Node) : Extended b n := ⟨x.val,by have := x.isLt; omega⟩

def newNode (b : BlockedBranch) {n : Nat} (x : Fin n) : Extended b n :=
  ⟨b.size + 1 + x.val,by have := x.isLt; omega⟩

theorem oldNode_inj {n : Nat} {x y : b.Node} (h : oldNode n x = oldNode n y) : x = y :=
  Fin.ext (congrArg (fun z : Extended b n => z.val) h)

private theorem oldNode_eq_zero {n : Nat} {x : b.Node} : oldNode n x = 0 ↔ x = 0 := by
  exact ⟨fun h => Fin.ext (congrArg (fun z : Extended b n => z.val) h),
    fun h => Fin.ext (congrArg (fun z : b.Node => z.val) h)⟩

private theorem newNode_ne_zero {n : Nat} (x : Fin n) : b.newNode x ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change b.size + 1 + x.val = 0 at hv
  omega

private theorem old_ne_new {n : Nat} (x : b.Node) (y : Fin n) : oldNode n x ≠ b.newNode y := by
  intro h
  have hv := congrArg Fin.val h
  change x.val = b.size + 1 + y.val at hv
  have hlt := x.isLt
  omega

private def onExtended {α : Type} {n : Nat} (old : b.Node → α) (new : Fin n → α)
    (x : Extended b n) : α :=
  if h : x.val < b.size + 1 then old ⟨x.val,h⟩
  else new ⟨x.val - (b.size + 1),by have := x.isLt; omega⟩

@[simp] theorem onExtended_old {α : Type} {n : Nat} (old : b.Node → α)
    (new : Fin n → α) (x : b.Node) : onExtended old new (oldNode n x) = old x := by
  simp [onExtended,oldNode,x.isLt]

@[simp] private theorem onExtended_new {α : Type} {n : Nat} (old : b.Node → α)
    (new : Fin n → α) (x : Fin n) : onExtended old new (b.newNode x) = new x := by
  unfold onExtended
  have hn : ¬ (b.newNode x).val < b.size + 1 := by
    change ¬ b.size + 1 + x.val < b.size + 1
    omega
  rw [dite_eq_right hn]
  congr 1
  apply Fin.ext
  change b.size + 1 + x.val - (b.size + 1) = x.val
  omega

theorem extended_cases {n : Nat} (x : Extended b n) :
    (∃ y : b.Node, x = oldNode n y) ∨ ∃ y : Fin n, x = b.newNode y := by
  by_cases h : x.val < b.size + 1
  · exact .inl ⟨⟨x.val,h⟩,rfl⟩
  · have hlt := x.isLt
    refine .inr ⟨⟨x.val - (b.size + 1),by omega⟩,Fin.ext ?_⟩
    change x.val = b.size + 1 + (x.val - (b.size + 1))
    omega

private def freshPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun x =>
    ((List.finRange n).filter (· != x)).map fun y => (x,y)

private theorem freshPairs_ne {n : Nat} {x y : Fin n} (h : (x,y) ∈ freshPairs n) : x ≠ y := by
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp h
  obtain ⟨c,hc,he⟩ := List.mem_map.mp ha
  cases he
  exact Ne.symm (bne_iff_ne.mp (List.mem_filter.mp hc).2)

/-- Allocate a group of children with an explicit inequality for every pair.
Every new node has the same designated parent. Existing node indices and
labels are retained, and blocking pointers are recomputed by the caller. -/
def appendChildren (b : BlockedBranch) (n : Nat) (x : b.Node) (r : OrientedRole)
    (c : Concept) : BlockedBranch where
  size := b.size + n
  parent := onExtended (fun y => oldNode n (b.parent y)) (fun _ => oldNode n x)
  parent_lt := by
    intro y hy
    rcases extended_cases y with ⟨w,rfl⟩ | ⟨w,rfl⟩
    · rw [onExtended_old]
      exact b.parent_lt w (fun h => hy (oldNode_eq_zero.mpr h))
    · rw [onExtended_new]
      change x.val < b.size + 1 + w.val
      have hx := x.isLt
      omega
  labels := onExtended b.labels (fun _ => [c])
  guardLabels := onExtended b.guardLabels (fun _ => [])
  down := onExtended b.down (fun _ => if r.2 then [] else [r.1])
  up := onExtended b.up (fun _ => if r.2 then [r.1] else [])
  loops := onExtended b.loops (fun _ => [])
  unequal := b.unequal.map (fun (u,v) => (oldNode n u,oldNode n v)) ++
    (freshPairs n).map (fun (u,v) => (b.newNode u,b.newNode v))
  unequal_siblings := by
    intro y z h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨u,v⟩,huv,he⟩ := List.mem_map.mp h
      cases he
      have ⟨h₁,h₂,h₃⟩ := b.unequal_siblings u v huv
      exact ⟨(not_congr oldNode_eq_zero).mpr h₁,(not_congr oldNode_eq_zero).mpr h₂,by simp [h₃]⟩
    · obtain ⟨⟨u,v⟩,_,he⟩ := List.mem_map.mp h
      cases he
      exact ⟨newNode_ne_zero u,newNode_ne_zero v,by simp⟩
  blockedBy := fun _ => none

private theorem appendChild_old {n : Nat} {x a z : b.Node} {r : OrientedRole} {c : Concept} :
    (b.appendChildren n x r c).Child (oldNode n a) (oldNode n z) ↔ b.Child a z := by
  change oldNode n z ≠ 0 ∧
    onExtended (fun y => oldNode n (b.parent y)) (fun _ => oldNode n x) (oldNode n z) =
      oldNode n a ↔ _
  rw [onExtended_old]
  exact and_congr (not_congr oldNode_eq_zero) ⟨oldNode_inj,congrArg (oldNode n)⟩

theorem appendChild_new {n : Nat} {x a : b.Node} {z : Fin n}
    {r : OrientedRole} {c : Concept} :
    (b.appendChildren n x r c).Child (oldNode n a) (b.newNode z) ↔ a = x := by
  change b.newNode z ≠ 0 ∧
    onExtended (fun y => oldNode n (b.parent y)) (fun _ => oldNode n x) (b.newNode z) =
      oldNode n a ↔ _
  rw [onExtended_new]
  exact ⟨fun h => (oldNode_inj h.2).symm,fun h => ⟨newNode_ne_zero _,congrArg (oldNode n) h.symm⟩⟩

private theorem fresh_has_no_child {n : Nat} {x : b.Node} {y : Fin n} {z : Extended b n}
    {r : OrientedRole} {c : Concept} : ¬ (b.appendChildren n x r c).Child (b.newNode y) z := by
  intro h
  rcases extended_cases z with ⟨z,rfl⟩ | ⟨z,rfl⟩
  · have hh := h.2
    change onExtended (fun u => oldNode n (b.parent u)) (fun _ => oldNode n x) (oldNode n z)
      = b.newNode y at hh
    rw [onExtended_old] at hh
    exact old_ne_new _ _ hh
  · have hh := h.2
    change onExtended (fun u => oldNode n (b.parent u)) (fun _ => oldNode n x) (b.newNode z)
      = b.newNode y at hh
    rw [onExtended_new] at hh
    exact old_ne_new _ _ hh

private theorem appendEdge_old {n : Nat} {x a z : b.Node} {r s : OrientedRole} {c : Concept} :
    (b.appendChildren n x r c).Edge s (oldNode n a) (oldNode n z) ↔ b.Edge s a z := by
  unfold Edge
  rw [appendChild_old,appendChild_old]
  simp only [Down,appendChildren,onExtended_old]
  exact or_congr (and_congr ⟨oldNode_inj,congrArg (oldNode n)⟩ Iff.rfl) Iff.rfl

private theorem appendEdge_new {n : Nat} {x a : b.Node} {z : Fin n}
    {r s : OrientedRole} {c : Concept} :
    (b.appendChildren n x r c).Edge s (oldNode n a) (b.newNode z) ↔ a = x ∧ s = r := by
  unfold Edge
  rw [appendChild_new]
  have hn := fresh_has_no_child (x := x) (y := z) (z := oldNode n a) (r := r) (c := c)
  have hne := old_ne_new (b := b) a z
  rw [or_iff_right (fun h => hne h.1), or_iff_left (fun h => hn h.1)]
  simp only [Down,appendChildren,onExtended_new]
  apply and_congr_right
  intro _
  rcases s with ⟨s,_ | _⟩ <;> rcases r with ⟨r,_ | _⟩ <;> simp

private theorem appendEdge_fresh_fresh {n : Nat} {x : b.Node} {a z : Fin n}
    {r s : OrientedRole} {c : Concept} :
    ¬ (b.appendChildren n x r c).Edge s (b.newNode a) (b.newNode z) := by
  rintro (⟨_,hl⟩ | ⟨he,_⟩ | ⟨he,_⟩)
  · simp [appendChildren,onExtended_new] at hl
  · exact fresh_has_no_child he
  · exact fresh_has_no_child he

theorem role_in_closure {p : Problem} {goal : Concept} (hm : goal ∈ clos p)
    {r : IRI} (hr : r ∈ conceptRoles goal) : r ∈ roleNames p := by
  have hs : r ∈ (clos p).flatMap conceptRoles := List.mem_flatMap.mpr ⟨goal,hm,hr⟩
  simp [roleNames,hs]

theorem appendChildren_within {p : Problem} {rank : Rank} (hw : b.Within rank p) (n : Nat)
    (x : b.Node) (r : OrientedRole) (c : Concept) (hc : c ∈ clos p) (hr : r.1 ∈ roleNames p) :
    (b.appendChildren n x r c).Within rank p := by
  constructor
  · intro y d hd
    change d ∈ onExtended b.labels (fun _ => [c]) y at hd
    rcases extended_cases y with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · rw [onExtended_old] at hd
      exact hw.labels z hd
    · rw [onExtended_new] at hd
      exact List.mem_singleton.mp hd ▸ hc
  · intro y g hg
    change g ∈ onExtended b.guardLabels (fun _ => []) y at hg
    rcases extended_cases y with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · rw [onExtended_old] at hg
      exact hw.guards z hg
    · rw [onExtended_new] at hg
      exact (List.not_mem_nil hg).elim
  · intro y
    rcases extended_cases y with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · simpa only [appendChildren,onExtended_old] using hw.roles z
    · simp only [appendChildren,onExtended_new]
      have hs : [r.1] ⊆ roleNames p := fun _ ha => List.mem_singleton.mp ha ▸ hr
      cases r.2 <;> simp_all

private theorem Realizes.append_realizes {i : Interpretation datatypeMap} {env : b.Node → i.Object}
    (he : b.Realizes i env) {x : b.Node} {r : OrientedRole} {c : Concept} {n : Nat}
    (witness : Fin n → i.Object) (inj : ∀ a d, witness a = witness d → a = d)
    (sat : ∀ a, holdsOriented i r (env x) (witness a) ∧ holds i (witness a) c) :
    (b.appendChildren n x r c).Realizes i (onExtended env witness) := by
  constructor
  case labels =>
    intro y d hd
    rcases extended_cases y with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · simp only [appendChildren,onExtended_old] at hd ⊢
      exact he.labels z d hd
    · simp only [appendChildren,onExtended_new] at hd ⊢
      exact List.mem_singleton.mp hd ▸ (sat z).2
  case guards =>
    intro y g hg
    rcases extended_cases y with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · simp only [appendChildren,onExtended_old] at hg ⊢
      exact he.guards z g hg
    · simp [appendChildren,onExtended_new] at hg
  case unequal =>
    intro y z h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨a,d⟩,had,h⟩ := List.mem_map.mp h
      cases h
      simpa only [onExtended_old] using he.unequal a d had
    · obtain ⟨⟨a,d⟩,had,h⟩ := List.mem_map.mp h
      cases h
      simp only [onExtended_new]
      exact fun h => freshPairs_ne had (inj _ _ h)
  case edges =>
    intro s y z h
    rcases extended_cases y with ⟨y,rfl⟩ | ⟨y,rfl⟩ <;>
      rcases extended_cases z with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · simp only [onExtended_old]
      exact he.edges s y z (appendEdge_old.mp h)
    · obtain ⟨rfl,rfl⟩ := appendEdge_new.mp h
      simpa only [onExtended_old,onExtended_new] using (sat z).1
    · apply (orientation_flip i s _ _).mp
      obtain ⟨hy,hr⟩ := appendEdge_new.mp ((edge_converse _ s _ _).mpr h)
      simp only [onExtended_old,onExtended_new]
      rw [hr,hy]
      exact (sat y).1
    · exact (appendEdge_fresh_fresh h).elim

private theorem realize_count {α : Type} {n : Nat} {q : α → Prop} (h : AtLeast n q) :
    ∃ f : Fin n → α, (∀ i j, f i = f j → i = j) ∧ ∀ i, q (f i) := by
  obtain ⟨xs,hlen,hn,hx⟩ := h
  have idx (i : Fin n) : i.val < xs.length := hlen.symm ▸ i.isLt
  refine ⟨fun i => xs[i.val]'(idx i),?_,fun i => hx _ (List.getElem_mem (idx i))⟩
  intro i j hj
  exact Fin.ext (hn.eq_of_getElem_eq (idx i) (idx j) hj)

def ConstrainedTree.appendFresh (s : ConstrainedTree) (x : s.tree.Node) (r : OrientedRole)
    (c : Concept) (n : Nat) : ConstrainedTree :=
  ⟨s.tree.appendChildren n x r c,s.extraUnequal.map (fun (a,d) => (oldNode n a,oldNode n d))⟩

def appendFresh_map (s : ConstrainedTree) (x : s.tree.Node) (r : OrientedRole)
    (c : Concept) (n : Nat) : WitnessMap s (s.appendFresh x r c n) none := by
  apply extensionWitnessMap (oldNode n) oldNode_inj (oldNode_eq_zero.mpr rfl)
    (fun h => appendChild_old.mpr h) (fun h => appendEdge_old.mpr h)
  · intro y h hmem
    change h ∈ onExtended s.tree.labels (fun _ => [c]) (oldNode n y)
    rwa [onExtended_old]
  · intro y z h
    have transport {a d : s.tree.Node}
        (h : (a,d) ∈ s.tree.unequal ∨ (a,d) ∈ s.extraUnequal) :
        (oldNode n a,oldNode n d) ∈ (s.appendFresh x r c n).tree.unequal ∨
        (oldNode n a,oldNode n d) ∈ (s.appendFresh x r c n).extraUnequal := by
      rcases h with h | h
      · exact .inl (List.mem_append_left _ (List.mem_map_of_mem h))
      · exact .inr (List.mem_map_of_mem h)
    exact h.elim (fun h => .inl (transport h)) (fun h => .inr (transport h))

/-- Allocation installs a protected group of the requested size, including
the explicit inequality for every pair of distinct fresh children. -/
theorem ConstrainedTree.appendFresh_protected (s : ConstrainedTree) (x : s.tree.Node)
    (r : OrientedRole) (c : Concept) (n : Nat) :
    (s.appendFresh x r c n).ProtectedWitnesses (oldNode n x) r c n := by
  let fresh (k : Fin n) : (s.appendFresh x r c n).tree.Node := s.tree.newNode k
  have inj {a d : Fin n} (h : fresh a = fresh d) : a = d := by
    have eq := congrArg Fin.val h
    change s.tree.size + 1 + a.val = s.tree.size + 1 + d.val at eq
    exact Fin.ext (by omega)
  have apart {a d : Fin n} (h : a ≠ d) : (a,d) ∈ freshPairs n := by
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_finRange a,List.mem_map.mpr ⟨d,?_ ,rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange d,bne_iff_ne.mpr (Ne.symm h)⟩
  have nd := List.nodup_finRange n
  refine ⟨(List.finRange n).map fresh,by simp, List.pairwise_map.mpr (nd.imp (fun h e => h (inj e))),
    List.pairwise_map.mpr (nd.imp (fun h => .inl (.inl
      (List.mem_append_right _ (List.mem_map_of_mem (apart h)))))),?_⟩
  intro y hm
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
  refine ⟨appendEdge_new.mpr ⟨rfl,rfl⟩,?_⟩
  change c ∈ onExtended s.tree.labels (fun _ => [c]) (s.tree.newNode k)
  rw [onExtended_new]
  exact List.mem_singleton_self c

def generate {p : Problem} {rank : Rank} (x : b.Node) (r : OrientedRole) (c : Concept) (n : Nat)
    (hc : b.Within rank p → c ∈ clos p) (hr : b.Within rank p → r.1 ∈ roleNames p)
    (ensure : ∀ (i : Interpretation datatypeMap) (env : b.Node → i.Object),
      b.Realizes i env → AtLeast n (fun y => holdsOriented i r (env x) y ∧ holds i y c)) :
    BlockedTransition rank p b where
  branches := [b.appendChildren n x r c]
  preserves := by
    rintro ⟨i,hm,env,he⟩
    obtain ⟨w,hDistinct,hw⟩ := realize_count (ensure i env he)
    exact ⟨_,List.mem_singleton_self _,i,hm,_,he.append_realizes w hDistinct hw⟩
  within := by
    intro hw y hy
    obtain rfl := List.mem_singleton.mp hy
    exact appendChildren_within hw n x r c (hc hw) (hr hw)
  root := by
    intro hroot next hn
    obtain rfl := List.mem_singleton.mp hn
    have e : oldNode n (0 : b.Node) = 0 := oldNode_eq_zero.mpr rfl
    change p.root ∈ onExtended b.labels (fun _ => [c]) (0 : Extended b n)
    rw [←e,onExtended_old]
    exact hroot
  lift xs := {
    branches := [ConstrainedTree.appendFresh ⟨b,xs⟩ x r c n]
    preserves := by
      rintro ⟨i,hm,e,he,hn⟩
      obtain ⟨w,hw,hs⟩ := realize_count (ensure i e he)
      refine ⟨_,List.mem_singleton_self _,i,hm,_,he.append_realizes w hw hs,?_⟩
      intro a d h
      obtain ⟨⟨a',d'⟩,hin,hh⟩ := List.mem_map.mp h
      cases hh
      simpa only [onExtended_old] using hn a' d' hin
    within := by
      intro hw next hn
      obtain rfl := List.mem_singleton.mp hn
      exact appendChildren_within hw n x r c (hc hw) (hr hw)
    root := by
      intro hroot next hn
      obtain rfl := List.mem_singleton.mp hn
      have e : oldNode n (0 : b.Node) = 0 := oldNode_eq_zero.mpr rfl
      change p.root ∈ onExtended b.labels (fun _ => [c]) (0 : Extended b n)
      rw [←e,onExtended_old]
      exact hroot
    protects := by
      intro next hn
      obtain rfl := List.mem_singleton.mp hn
      exact ⟨none,⟨appendFresh_map ⟨b,xs⟩ x r c n⟩⟩ }

def generateSome {p : Problem} {rank : Rank} {x : b.Node} {r : OrientedRole} {c : Concept}
    (hl : .some r c ∈ b.labels x) : BlockedTransition rank p b :=
  generate x r c 1 (fun hw => clos_operands (hw.labels x hl) (by simp [operands]))
    (fun hw => role_in_closure (hw.labels x hl) (by simp [conceptRoles]))
    (by
      intro i env he
      obtain ⟨y,hy⟩ := he.labels x _ hl
      exact ⟨[y],rfl,by simp,by simpa⟩)

def generateMin {p : Problem} {rank : Rank} {x : b.Node} {r : OrientedRole} {c : Concept} {n : Nat}
    (hl : .min n r c ∈ b.labels x) : BlockedTransition rank p b :=
  generate x r c n (fun hw => clos_operands (hw.labels x hl) (by simp [operands]))
    (fun hw => role_in_closure (hw.labels x hl) (by simp [conceptRoles]))
    (fun _ _ he => he.labels x _ hl)



end BlockedBranch
end Sabrina.OWL2.SROIQD.Termination
