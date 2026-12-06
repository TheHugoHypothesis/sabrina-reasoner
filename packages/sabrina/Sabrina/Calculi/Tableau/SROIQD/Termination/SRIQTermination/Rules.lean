import Sabrina.Calculi.Tableau.SROIQD.Termination.SRIQTermination.Core

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedBranch

variable {b : BlockedBranch}

def Local (b : BlockedBranch) (x y : b.Node) : Prop :=
  x = y ∨ b.Child x y ∨ b.Child y x

instance (x y : b.Node) : Decidable (b.Child x y) :=
  inferInstanceAs (Decidable (y ≠ 0 ∧ b.parent y = x))

theorem Edge.local {r : OrientedRole} {x y : b.Node} (h : b.Edge r x y) : b.Local x y :=
  h.elim (fun a => .inl a.1) (fun a => a.elim (fun c => .inr (.inl c.1)) (fun c => .inr (.inr c.1)))

def addNamedEdge (b : BlockedBranch) (r : IRI) (x y : b.Node) : BlockedBranch :=
  { b with
    loops := fun z => if z = x ∧ z = y then addOnce r (b.loops z) else b.loops z
    down := fun z => if b.Child x z ∧ z = y then addOnce r (b.down z) else b.down z
    up := fun z => if b.Child y z ∧ z = x then addOnce r (b.up z) else b.up z
    blockedBy := fun _ => none }

theorem mem_addWhere {α : Type} [DecidableEq α] {a d : α} {xs : List α}
    (h : Prop) [Decidable h] :
    d ∈ (if h then addOnce a xs else xs) ↔ (h ∧ d = a) ∨ d ∈ xs := by
  by_cases hh : h <;> simp [hh,mem_addOnce]

theorem addNamedEdge_iff {r s : IRI} {x y a c : b.Node} :
    (b.addNamedEdge r x y).Edge (s,false) a c ↔
      b.Edge (s,false) a c ∨ (s = r ∧ a = x ∧ c = y ∧ b.Local x y) := by
  change (a = c ∧ s ∈ (if a = x ∧ a = y then addOnce r (b.loops a) else b.loops a) ∨
    (b.Child a c ∧ s ∈ (if b.Child x c ∧ c = y then addOnce r (b.down c) else b.down c)) ∨
    (b.Child c a ∧ s ∈ (if b.Child y a ∧ a = x then addOnce r (b.up a) else b.up a))) ↔
    (a = c ∧ s ∈ b.loops a ∨ (b.Child a c ∧ s ∈ b.down c) ∨
      (b.Child c a ∧ s ∈ b.up a)) ∨ (s = r ∧ a = x ∧ c = y ∧ b.Local x y)
  simp only [mem_addWhere,Local]
  constructor
  · rintro (⟨h,⟨⟨hx,hy⟩,hr⟩ | he⟩ | ⟨h,⟨⟨hp,hy⟩,hr⟩ | he⟩ |
      ⟨h,⟨⟨hp,hx⟩,hr⟩ | he⟩)
    · exact .inr ⟨hr,hx,h.symm.trans hy,hx.symm.trans hy |> Or.inl⟩
    · exact .inl (.inl ⟨h,he⟩)
    · exact .inr ⟨hr,h.2.symm.trans hp.2,hy,.inr (.inl (hy ▸ hp))⟩
    · exact .inl (.inr (.inl ⟨h,he⟩))
    · exact .inr ⟨hr,hx,h.2.symm.trans hp.2,.inr (.inr (hx ▸ hp))⟩
    · exact .inl (.inr (.inr ⟨h,he⟩))
  · rintro ((⟨h,he⟩ | ⟨h,he⟩ | ⟨h,he⟩) | ⟨rfl,rfl,rfl,hl⟩)
    · exact .inl ⟨h,.inr he⟩
    · exact .inr (.inl ⟨h,.inr he⟩)
    · exact .inr (.inr ⟨h,.inr he⟩)
    · rcases hl with h | h | h
      · exact .inl ⟨h,.inl ⟨⟨rfl,h⟩,rfl⟩⟩
      · exact .inr (.inl ⟨h,.inl ⟨⟨h,rfl⟩,rfl⟩⟩)
      · exact .inr (.inr ⟨h,.inl ⟨⟨h,rfl⟩,rfl⟩⟩)

def addEdge (b : BlockedBranch) (r : OrientedRole) (x y : b.Node) : BlockedBranch :=
  b.addNamedEdge r.1 (if r.2 then y else x) (if r.2 then x else y)

theorem addEdge_retains {r s : OrientedRole} {x y a c : b.Node}
    (he : b.Edge s a c) : (b.addEdge r x y).Edge s a c := by
  rcases s with ⟨s,_ | _⟩
  · exact addNamedEdge_iff.mpr (.inl he)
  · apply ((b.addEdge r x y).edge_converse (s,false) c a).mpr
    exact addNamedEdge_iff.mpr (.inl ((b.edge_converse (s,false) c a).mp he))

private theorem Realizes.addNamedEdge {i : Interpretation datatypeMap} {env : b.Node → i.Object}
    (hre : b.Realizes i env) {r : IRI} {x y : b.Node} (he : i.objectProperties r (env x) (env y)) :
    (b.addNamedEdge r x y).Realizes i env := by
  refine ⟨hre.labels,?_,hre.guards,hre.unequal⟩
  have forward : ∀ s a c, (b.addNamedEdge r x y).Edge (s,false) a c →
      holdsOriented i (s,false) (env a) (env c) := by
    intro s a c hs
    rcases addNamedEdge_iff.mp hs with hs | ⟨er,ea,ec,_⟩
    · exact hre.edges _ _ _ hs
    · rw [er,ea,ec]; exact he
  rintro ⟨s,_ | _⟩ a c hs
  · exact forward s a c hs
  · exact forward s c a (((b.addNamedEdge r x y).edge_converse (s,false) c a).mp hs)

theorem Realizes.addEdge {i : Interpretation datatypeMap} {env : b.Node → i.Object}
    (hre : b.Realizes i env) {r : OrientedRole} {x y : b.Node}
    (he : holdsOriented i r (env x) (env y)) : (b.addEdge r x y).Realizes i env := by
  rcases r with ⟨r,_ | _⟩ <;> exact hre.addNamedEdge he

private theorem addNamedEdge_within {rank : Rank} {p : Problem} {r : IRI}
    (hw : b.Within rank p) (x y : b.Node) (hr : r ∈ roleNames p) :
    (b.addNamedEdge r x y).Within rank p := by
  refine ⟨hw.labels,hw.guards,?_⟩
  intro a
  change b.Node at a
  refine ⟨?_,?_,?_⟩
  · intro z h
    change z ∈ (if b.Child x a ∧ a = y then addOnce r (b.down a) else b.down a) at h
    rcases (mem_addWhere (b.Child x a ∧ a = y)).mp h with ⟨_,rfl⟩ | h
    · exact hr
    · exact (hw.roles a).1 h
  · intro z h
    change z ∈ (if b.Child y a ∧ a = x then addOnce r (b.up a) else b.up a) at h
    rcases (mem_addWhere (b.Child y a ∧ a = x)).mp h with ⟨_,rfl⟩ | h
    · exact hr
    · exact (hw.roles a).2.1 h
  · intro z h
    change z ∈ (if a = x ∧ a = y then addOnce r (b.loops a) else b.loops a) at h
    rcases (mem_addWhere (a = x ∧ a = y)).mp h with ⟨_,rfl⟩ | h
    · exact hr
    · exact (hw.roles a).2.2 h

def edgeStep {p : Problem} {rank : Rank} (r : OrientedRole) (x y : b.Node)
    (hr : b.Within rank p → r.1 ∈ roleNames p)
    (entails : ∀ (i : Interpretation datatypeMap) (env : b.Node → i.Object),
      p.Models i → b.Realizes i env → holdsOriented i r (env x) (env y)) :
    BlockedTransition rank p b where
  branches := [b.addEdge r x y]
  preserves := by
    rintro ⟨i,hm,env,he⟩
    exact ⟨_,List.mem_singleton_self _,i,hm,env,he.addEdge (entails i env hm he)⟩
  within := by
    intro hw next hn
    obtain rfl := List.mem_singleton.mp hn
    have h := hr hw
    rcases r with ⟨r,_ | _⟩ <;> exact addNamedEdge_within hw _ _ h
  root := by
    intro hroot next hn
    obtain rfl := List.mem_singleton.mp hn
    exact hroot
  lift xs := {
    branches := [⟨b.addEdge r x y,xs⟩]
    preserves := by
      rintro ⟨i,hm,e,he,hn⟩
      exact ⟨_,List.mem_singleton_self _,i,hm,e,he.addEdge (entails i e hm he),hn⟩
    within := by
      intro hw next hn
      obtain rfl := List.mem_singleton.mp hn
      have h := hr hw
      rcases r with ⟨r,_ | _⟩ <;> exact addNamedEdge_within hw _ _ h
    root := by
      intro hroot next hn
      obtain rfl := List.mem_singleton.mp hn
      exact hroot
    protects := by
      intro next hn
      obtain rfl := List.mem_singleton.mp hn
      exact ⟨none,⟨extensionWitnessMap id (fun e => e) rfl (fun h => h)
        addEdge_retains (fun h => h) (fun h => h)⟩⟩ }

def expandRoleRule {p : Problem} {rank : Rank} {q : OrientedRole × OrientedRole}
    (hq : q ∈ p.rules) {x y : b.Node} (he : b.Edge q.1 x y) : BlockedTransition rank p b :=
  edgeStep q.2 x y
    (fun _ => by
      have h : q.2.1 ∈ p.rules.flatMap (fun (r,s) => [r.1,s.1]) :=
        List.mem_flatMap.mpr ⟨q,hq,by simp⟩
      simp [roleNames,h])
    (fun _ env hm hre => hm.rules q hq (env x) (env y) (hre.edges _ _ _ he))

def expandReflexive {p : Problem} {rank : Rank} {r : IRI} (hr : r ∈ p.chars.reflexive)
    (x : b.Node) : BlockedTransition rank p b :=
  edgeStep (r,false) x x (fun _ => by simp [roleNames,hr])
    (fun _ env hm _ => hm.reflexive r hr (env x))

def expandSelf {p : Problem} {rank : Rank} {r : OrientedRole} {x : b.Node}
    (hl : .self r true ∈ b.labels x) : BlockedTransition rank p b :=
  edgeStep r x x
    (fun hw => role_in_closure (hw.labels x hl) (by simp [conceptRoles]))
    (fun _ _ _ he => he.labels _ _ hl)


/-- A nodewise collision is the semantic premise for an upper-bound merge. -/
theorem maximum_collision {i : Interpretation datatypeMap} {env : b.Node → i.Object}
    (he : b.Realizes i env) {x : b.Node} {r : OrientedRole} {c : Concept} {n : Nat}
    (maximum : .max n r c ∈ b.labels x) {neighbors : List b.Node}
    (len : neighbors.length = n + 1)
    (distinct : neighbors.Nodup)
    (qualified : ∀ y ∈ neighbors, b.Edge r x y ∧ c ∈ b.labels y) :
    ∃ y ∈ neighbors, ∃ z ∈ neighbors, y ≠ z ∧ env y = env z := by
  classical
  apply Classical.byContradiction
  intro none
  apply he.labels x (.max n r c) maximum
  refine ⟨neighbors.map env,by simp [len],?_,?_⟩
  · apply List.pairwise_map.mpr
    apply distinct.imp_of_mem
    intro a z am zm neq eq
    exact none ⟨a,am,z,zm,neq,eq⟩
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact ⟨he.edges r x a (qualified a ha).1,he.labels a c (qualified a ha).2⟩

/-- If a child merges into its parent's predecessor, any inequality with
another child of the same parent changes from a sibling constraint into an
ancestor/descendant constraint. The existing sibling-only storage cannot
carry that pair on the unchanged portion of the tree. -/
theorem ancestor_inequality_requires_other_storage {keep center other : b.Node}
    (hc : b.Child keep center) (ho : b.Child center other) :
    (keep,other) ∉ b.unequal := by
  intro h
  obtain ⟨hn,_,hp⟩ := b.unequal_siblings keep other h
  have h₁ := b.parent_lt keep hn
  have h₂ := child_lt hc
  have h₃ : b.parent other = center := ho.2
  rw [hp,h₃] at h₁
  exact Nat.lt_asymm h₁ h₂

instance {r : OrientedRole} {x y : b.Node} : Decidable (b.Edge r x y) := by
  unfold Edge Down
  infer_instance

private theorem finite_all_nodes {P : b.Node → Prop} : (∀ x ∈ List.finRange (b.size+1), P x) ↔ ∀ x, P x :=
  ⟨fun h x => h x (List.mem_finRange x),fun h x _ => h x⟩

private theorem finite_count {P : b.Node → Prop} [∀ x, Decidable (P x)] {n : Nat} :
    n ≤ ((List.finRange (b.size + 1)).filter (fun x => decide (P x))).length ↔ AtLeast n P := by
  let eligible := (List.finRange (b.size + 1)).filter (fun x => decide (P x))
  have hm (x : b.Node) : x ∈ eligible ↔ P x := by simp [eligible]
  have hn : eligible.Nodup := (List.nodup_finRange _).filter _
  constructor
  · intro h
    change n ≤ eligible.length at h
    refine ⟨eligible.take n,by simp [Nat.min_eq_left h],hn.sublist (List.take_sublist ..),?_⟩
    intro x hx
    exact (hm x).mp ((List.take_sublist ..).subset hx)
  · rintro ⟨xs,hlen,hnd,hall⟩
    rw [← hlen]
    exact hnd.length_le_of_subset fun a hx => (hm a).mpr (hall a hx)

/-- The exact number of distinct template nodes that already qualify for
one restriction. This counts nodes, not occurrences of role labels. -/
def qualifiedCount (b : BlockedBranch) (x : b.Node) (r : OrientedRole) (c : Concept) : Nat :=
  ((List.finRange (b.size + 1)).filter
    (fun y => decide (b.Edge r x y ∧ c ∈ b.labels y))).length

theorem qualifiedCount_spec {x : b.Node} {r : OrientedRole} {c : Concept} {n : Nat} :
    n ≤ b.qualifiedCount x r c ↔ AtLeast n (fun y => b.Edge r x y ∧ c ∈ b.labels y) :=
  finite_count

private def hasPositiveLiteral (b : BlockedBranch) (x : b.Node) : Concept → Bool
  | .lit a false => (b.labels x).contains (.lit a true)
  | _ => false

private def hasNegativeLoop (b : BlockedBranch) (x : b.Node) : Concept → Bool
  | .self r false => decide (b.Edge r x x)
  | _ => false

/-- Decidable test covering all seven kinds of clashes in the blocked model
interface. It ranges only over stored facts and finite node indices. -/
def clashFreeCheck (b : BlockedBranch) (p : Problem) : Bool :=
  let ns := List.finRange (b.size+1)
  ns.all (fun x => !(b.labels x).contains .bottom &&
    !(b.labels x).any (b.hasPositiveLiteral x) &&
    !b.unequal.contains (x,x) &&
    !(b.labels x).any (b.hasNegativeLoop x)) &&
  p.chars.irreflexive.all (fun r => ns.all (fun x => !decide (b.Edge (r,false) x x))) &&
  p.chars.asymmetric.all (fun r => ns.all (fun x => ns.all (fun y =>
    !decide (b.Edge (r,false) x y ∧ b.Edge (r,false) y x)))) &&
  p.chars.disjoint.all (fun q => ns.all (fun x => ns.all (fun y =>
    !decide (b.Edge q.1 x y ∧ b.Edge q.2 x y))))

private theorem no_dual_literals {x : b.Node} :
    ((b.labels x).any (b.hasPositiveLiteral x)) = false ↔
      ∀ a, .lit a true ∈ b.labels x → .lit a false ∉ b.labels x := by
  rw [← Bool.not_eq_true,List.any_eq_true]
  constructor
  · intro h a hp hn
    exact h ⟨.lit a false,hn,List.contains_iff_mem.mpr hp⟩
  · rintro h ⟨c,hc,ht⟩
    cases c <;> try contradiction
    case lit a sign =>
      cases sign <;> try contradiction
      exact h a (List.contains_iff_mem.mp ht) hc

private theorem no_negative_loop {x : b.Node} :
    ((b.labels x).any (b.hasNegativeLoop x)) = false ↔
      ∀ r, .self r false ∈ b.labels x → ¬ b.Edge r x x := by
  rw [← Bool.not_eq_true,List.any_eq_true]
  constructor
  · intro h r hl he
    exact h ⟨.self r false,hl,decide_eq_true he⟩
  · rintro h ⟨c,hc,ht⟩
    cases c <;> try contradiction
    case self r sign =>
      cases sign <;> try contradiction
      exact h r hc (of_decide_eq_true ht)

theorem contains_false {α : Type} [DecidableEq α] {xs : List α} {a : α} :
    xs.contains a = false ↔ a ∉ xs := by
  rw [← Bool.not_eq_true,List.contains_iff_mem]

theorem clashFreeCheck_iff {p : Problem} : b.clashFreeCheck p = true ↔ b.BlockedClashFree p := by
  simp only [clashFreeCheck,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',
    contains_false,finite_all_nodes,no_dual_literals,no_negative_loop,decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨locals,irr⟩,asym⟩,disj⟩
    exact ⟨fun x => (locals x).1.1.1,fun x => (locals x).1.1.2,
      fun x => (locals x).1.2,irr,fun r hr x y h h' => asym r hr x y ⟨h,h'⟩,
      disj,fun x => (locals x).2⟩
  · intro h
    exact ⟨⟨⟨fun x => ⟨⟨⟨h.bottom x,h.literal x⟩,h.unequal x⟩,h.selfNeg x⟩,
      h.irreflexive⟩,fun r hr x y hh => h.asymmetric r hr x y hh.1 hh.2⟩,h.disjoint⟩


def active (b : BlockedBranch) (x : b.Node) : Bool :=
  (b.blockedBy x).isNone && !(b.ancestors x).any (fun z => (b.blockedBy z).isSome)

theorem active_iff {x : b.Node} : b.active x = true ↔ b.Unblocked x := by
  simp only [active,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true',
    ← Bool.not_eq_true,List.any_eq_true,mem_ancestors,Unblocked,IndirectlyBlocked,
    DirectlyBlocked]

instance (x : b.Node) : Decidable (b.Unblocked x) :=
  decidable_of_iff (b.active x = true) active_iff

theorem edge_name_within {p : Problem} (hw : b.RolesWithin p)
    {x y : b.Node} {r : OrientedRole} (he : b.Edge r x y) : r.1 ∈ roleNames p := by
  rcases he with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
  · exact (hw x).2.2 h
  · rcases r with ⟨r,_ | _⟩
    · exact (hw y).1 h
    · exact (hw y).2.1 h
  · rcases r with ⟨r,_ | _⟩
    · exact (hw x).2.1 h
    · exact (hw x).1 h

def orientedNames (p : Problem) : List OrientedRole :=
  (roleNames p).flatMap (fun r => [(r,false),(r,true)])

private theorem oriented_mem {p : Problem} {r : OrientedRole} (h : r.1 ∈ roleNames p) :
    r ∈ orientedNames p := by
  rcases r with ⟨r,_ | _⟩ <;> exact List.mem_flatMap.mpr ⟨r,h,by simp⟩

/-- Upper-bound actions are isolated from the ordinary saturation rules.
The obligation records the exact restriction, active node and verified
excess of syntactically distinct template neighbors. -/
structure MergeRequired (b : BlockedBranch) where
  node : b.Node
  role : OrientedRole
  filler : Concept
  limit : Nat
  active : b.Unblocked node
  label : .max limit role filler ∈ b.labels node
  over : limit + 1 ≤ b.qualifiedCount node role filler

inductive Inspection (rank : Rank) (p : Problem) (b : BlockedBranch) (done : Prop) where
  | satisfied (proof : done)
  | step (transition : BlockedTransition rank p b)
  | merge (obligation : b.MergeRequired)

namespace Inspection

variable {rank : Rank} {p : Problem}

def map {P Q : Prop} (f : P → Q) :
    Inspection rank p b P → Inspection rank p b Q
  | .satisfied h => .satisfied (f h)
  | .step t => .step t
  | .merge m => .merge m

def thenCheck {P Q : Prop} (first : Inspection rank p b P)
    (rest : P → Inspection rank p b Q) : Inspection rank p b (P ∧ Q) :=
  match first with
  | .satisfied h => (rest h).map (And.intro h)
  | .step t => .step t
  | .merge m => .merge m

def forAll {α : Type} {P : α → Prop} (xs : List α)
    (f : ∀ a ∈ xs, Inspection rank p b (P a)) :
    Inspection rank p b (∀ a ∈ xs, P a) :=
  match xs with
  | [] => .satisfied (by simp)
  | a :: tail =>
    ((f a (List.mem_cons_self ..)).thenCheck fun _ =>
      forAll tail (fun z hz => f z (List.mem_cons_of_mem _ hz))).map (by
      intro h x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact h.2 x hx)

def forNodes {P : b.Node → Prop} (f : ∀ x, Inspection rank p b (P x)) :
    Inspection rank p b (∀ x, P x) :=
  (forAll (List.finRange (b.size+1)) (fun x _ => f x)).map finite_all_nodes.mp

def assuming {P Q : Prop} [Decidable P]
    (f : P → Inspection rank p b Q) : Inspection rank p b (P → Q) :=
  if h : P then (f h).map (fun hq _ => hq) else .satisfied (fun hp => (h hp).elim)

def check (goal : Prop) [Decidable goal]
    (expand : ¬ goal → BlockedTransition rank p b) : Inspection rank p b goal :=
  if h : goal then .satisfied h else .step (expand h)

end Inspection

def LabelLocal (rank : Rank) (p : Problem) (b : BlockedBranch) (x : b.Node) :
    Concept → Prop
  | .conj a c => a ∈ b.labels x ∧ c ∈ b.labels x
  | .disj a c => a ∈ b.labels x ∨ c ∈ b.labels x
  | .all r c => (⟨roleLanguage rank p r,c⟩ : Guard) ∈ b.guardLabels x
  | .self r true => b.Edge r x x
  | .max _ r c => ∀ y, b.Edge r x y → c ∈ b.labels y ∨ c.dual ∈ b.labels y
  | _ => True

def inspectLabel {rank : Rank} {p : Problem} (hi : p.SRIQInput rank) (x : b.Node)
    (c : Concept) (hc : c ∈ b.labels x) : Inspection rank p b (LabelLocal rank p b x c) :=
  match c with
  | .conj a d =>
    (Inspection.check (a ∈ b.labels x) (fun _ => expandConj hc true)).thenCheck
      (fun _ => Inspection.check (d ∈ b.labels x) (fun _ => expandConj hc false))
  | .disj a d => Inspection.check (a ∈ b.labels x ∨ d ∈ b.labels x) (fun _ => expandDisj hc)
  | .all r d =>
    Inspection.check ((⟨roleLanguage rank p r,d⟩ : Guard) ∈ b.guardLabels x)
      (fun _ => startGuard hi hc)
  | .self r true => Inspection.check (b.Edge r x x) (fun _ => expandSelf hc)
  | .max _ r d => Inspection.forNodes fun y =>
    Inspection.assuming (P := b.Edge r x y) fun _ =>
      Inspection.check (d ∈ b.labels y ∨ d.dual ∈ b.labels y) (fun _ => expandMaxQual y hc)
  | .top | .bottom | .lit .. | .nom .. | .self _ false | .some .. | .min ..
  | .dataSome .. | .dataAll .. | .dataValue .. | .dataMin .. | .dataMax .. => .satisfied trivial

private def AllLabels (rank : Rank) (p : Problem) (b : BlockedBranch) : Prop :=
  ∀ x, b.Unblocked x → ∀ c ∈ b.labels x, LabelLocal rank p b x c

def inspectLabels {rank : Rank} {p : Problem} (hi : p.SRIQInput rank) :
    Inspection rank p b (AllLabels rank p b) :=
  Inspection.forNodes fun x => Inspection.assuming fun _ =>
    Inspection.forAll (b.labels x) (inspectLabel hi x)

def inspectTBox {rank : Rank} {p : Problem} :
    Inspection rank p b (∀ q ∈ p.tbox, ∀ x, b.Unblocked x →
      q.sub.dual ∈ b.labels x ∨ q.sup ∈ b.labels x) :=
  Inspection.forAll p.tbox fun q hq => Inspection.forNodes fun x => Inspection.assuming fun _ =>
    Inspection.check (q.sub.dual ∈ b.labels x ∨ q.sup ∈ b.labels x) (fun _ => expandTBox x hq)

def inspectRules {rank : Rank} {p : Problem} :
    Inspection rank p b (∀ q ∈ p.rules, ∀ x y, b.Edge q.1 x y → b.Edge q.2 x y) :=
  Inspection.forAll p.rules fun q hq => Inspection.forNodes fun x => Inspection.forNodes fun y =>
    Inspection.assuming fun he => Inspection.check (b.Edge q.2 x y) (fun _ => expandRoleRule hq he)

def inspectReflexive {rank : Rank} {p : Problem} :
    Inspection rank p b (∀ r ∈ p.chars.reflexive, ∀ x, b.Edge (r,false) x x) :=
  Inspection.forAll p.chars.reflexive fun r hr => Inspection.forNodes fun x =>
    Inspection.check (b.Edge (r,false) x x) (fun _ => expandReflexive hr x)

def inspectGuardAccept {rank : Rank} {p : Problem} :
    Inspection rank p b (∀ x, ∀ g ∈ b.guardLabels x, g.state.nullable = true → g.filler ∈ b.labels x) :=
  Inspection.forNodes fun x => Inspection.forAll (b.guardLabels x) fun g hg =>
    Inspection.assuming fun ha => Inspection.check (g.filler ∈ b.labels x) (fun _ => acceptGuard hg ha)

def inspectGuardSteps {rank : Rank} {p : Problem} (hw : b.Within rank p) :
    Inspection rank p b (∀ x y r, b.Edge r x y → ∀ g ∈ b.guardLabels x, ∀ k ∈ g.advance r,
      k ∈ b.guardLabels y) :=
  (Inspection.forAll (orientedNames p) fun r _ =>
    Inspection.forNodes fun x => Inspection.forNodes fun y =>
      Inspection.assuming (P := b.Edge r x y) fun he =>
        Inspection.forAll (b.guardLabels x) fun g hg =>
          Inspection.forAll (g.advance r) fun k hk =>
            Inspection.check (k ∈ b.guardLabels y) (fun _ => advanceGuard hg he hk)).map
    (fun h x y r he => h r (oriented_mem (edge_name_within hw.roles he)) x y he)

private def Witnessed (b : BlockedBranch) (x : b.Node) : Concept → Prop
  | .some r c => ∃ y, b.Edge r x y ∧ c ∈ b.labels y
  | .min n r c => AtLeast n (fun y => b.Edge r x y ∧ c ∈ b.labels y)
  | _ => True

private theorem exists_iff_one {α : Type} {P : α → Prop} :
    (∃ x, P x) ↔ AtLeast 1 P := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨[x],rfl,by simp,by simpa⟩
  · rintro ⟨xs,hlen,_,hp⟩
    cases xs with
    | nil => contradiction
    | cons x xs => exact ⟨x,hp x (List.mem_cons_self ..)⟩

def inspectWitness {rank : Rank} {p : Problem} (x : b.Node) (c : Concept)
    (hc : c ∈ b.labels x) : Inspection rank p b (Witnessed b x c) :=
  match c with
  | .some r d =>
    (Inspection.check (1 ≤ b.qualifiedCount x r d) (fun _ => generateSome hc)).map
      (fun h => exists_iff_one.mpr (qualifiedCount_spec.mp h))
  | .min n r d =>
    (Inspection.check (n ≤ b.qualifiedCount x r d) (fun _ => generateMin hc)).map
      qualifiedCount_spec.mp
  | .top | .bottom | .lit .. | .nom .. | .self .. | .conj .. | .disj .. | .all .. | .max ..
  | .dataSome .. | .dataAll .. | .dataValue .. | .dataMin .. | .dataMax .. => .satisfied trivial

private def AllWitnessed (b : BlockedBranch) : Prop :=
  ∀ x, b.Unblocked x → ∀ c ∈ b.labels x, Witnessed b x c

def inspectWitnesses {rank : Rank} {p : Problem} :
    Inspection rank p b (AllWitnessed b) :=
  Inspection.forNodes fun x => Inspection.assuming fun _ =>
    Inspection.forAll (b.labels x) (inspectWitness x)

private def UpperBounded (b : BlockedBranch) (x : b.Node) : Concept → Prop
  | .max n r c => ¬ AtLeast (n+1) (fun y => b.Edge r x y ∧ c ∈ b.labels y)
  | _ => True

def inspectUpper {rank : Rank} {p : Problem} (x : b.Node) (hx : b.Unblocked x) (c : Concept)
    (hc : c ∈ b.labels x) : Inspection rank p b (UpperBounded b x c) :=
  match c with
  | .max n r d =>
    if h : n+1 ≤ b.qualifiedCount x r d then .merge ⟨x,r,d,n,hx,hc,h⟩
    else .satisfied (fun he => h (qualifiedCount_spec.mpr he))
  | .top | .bottom | .lit .. | .nom .. | .self .. | .conj .. | .disj .. | .all .. | .some .. | .min ..
  | .dataSome .. | .dataAll .. | .dataValue .. | .dataMin .. | .dataMax .. => .satisfied trivial

private def AllUpperBounded (b : BlockedBranch) : Prop :=
  ∀ x, b.Unblocked x → ∀ c ∈ b.labels x, UpperBounded b x c

def inspectUpperBounds {rank : Rank} {p : Problem} :
    Inspection rank p b (AllUpperBounded b) :=
  Inspection.forNodes fun x => Inspection.assuming fun hx =>
    Inspection.forAll (b.labels x) (inspectUpper x hx)

/-- The rule sweep reports a merge obligation separately from saturation.
Every ordinary step already carries a realization-preservation proof. -/
inductive Sweep (rank : Rank) (p : Problem) (b : BlockedBranch) where
  | step (transition : BlockedTransition rank p b)
  | saturated (clashFree : b.BlockedClashFree p) (complete : b.BlockedSaturated rank p)
  | merge (obligation : b.MergeRequired)

def sweep {rank : Rank} {p : Problem} (hi : p.SRIQInput rank) (b : BlockedBranch)
    (hw : b.Within rank p) (root : p.root ∈ b.labels 0) : Sweep rank p b.reblock :=
  if hc : b.reblock.clashFreeCheck p = true then
    let completed := inspectLabels (b := b.reblock) hi
    let result := completed.thenCheck fun _ => inspectTBox.thenCheck fun _ =>
      inspectRules.thenCheck fun _ => inspectReflexive.thenCheck fun _ =>
        (inspectGuardSteps (reblock_within hw)).thenCheck fun _ => inspectGuardAccept.thenCheck fun _ =>
          inspectUpperBounds.thenCheck fun _ => inspectWitnesses
    match result with
    | .step t => .step t
    | .merge m => .merge m
    | .satisfied ⟨labels, tbox, rules, refl, guards, accepts, upper, witnesses⟩ =>
      .saturated (clashFreeCheck_iff.mp hc) {
        blocking := reblock_valid b
        root := root
        conj := fun x hx a c h => labels x hx (.conj a c) h
        disj := fun x hx a c h => labels x hx (.disj a c) h
        some := fun x hx r c h => witnesses x hx (.some r c) h
        min := fun x hx n r c h => witnesses x hx (.min n r c) h
        maxQual := fun x hx n r c h => labels x hx (.max n r c) h
        maxBound := fun x hx n r c h => upper x hx (.max n r c) h
        selfPos := fun x hx r h => labels x hx (.self r true) h
        tbox := tbox
        rules := rules
        reflexive := refl
        guardStart := fun x hx r c h => labels x hx (.all r c) h
        guardStep := guards
        guardAccept := accepts }
  else .step (BlockedTransition.close (fun h => hc (clashFreeCheck_iff.mpr h)))


theorem retained_parent {drop x : b.Node} (hx : x ∈ b.retained drop) (hn : x ≠ 0) :
    b.parent x ∈ b.retained drop := by
  have ha : b.Anc (b.parent x) x := .parent ⟨hn,rfl⟩
  have h := (mem_retained.mp hx).2
  exact mem_retained.mpr ⟨fun e => h (e ▸ ha),fun h' => h (h'.trans ha)⟩

theorem retained_root {drop : b.Node} (hd : drop ≠ 0) : 0 ∈ b.retained drop :=
  mem_retained.mpr ⟨Ne.symm hd,fun h => Nat.not_lt_zero _ h.lt⟩

private theorem retained_nodup (drop : b.Node) : (b.retained drop).Nodup :=
  (List.nodup_finRange _).filter _

private theorem retained_sorted (drop : b.Node) :
    (b.retained drop).Pairwise (fun a c => a.val < c.val) := by
  apply List.Pairwise.filter
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hlt
  simpa only [List.getElem_finRange,Fin.val_cast] using hlt

def pruneSize (b : BlockedBranch) (drop : b.Node) : Nat := (b.retained drop).length - 1

theorem pruneLength {drop : b.Node} (hd : drop ≠ 0) :
    b.pruneSize drop + 1 = (b.retained drop).length := by
  have hn := List.length_pos_of_mem (retained_root hd)
  dsimp [pruneSize]
  omega

abbrev Pruned (b : BlockedBranch) (drop : b.Node) := Fin (b.pruneSize drop+1)

def source {drop : b.Node} (hd : drop ≠ 0) (x : b.Pruned drop) : b.Node :=
  (b.retained drop)[x.val]'(pruneLength hd ▸ x.isLt)

theorem source_mem {drop : b.Node} (hd : drop ≠ 0) (x : b.Pruned drop) :
    source hd x ∈ b.retained drop :=
  List.getElem_mem _

def compact {drop x : b.Node} (hd : drop ≠ 0) (hx : x ∈ b.retained drop) :
    b.Pruned drop :=
  ⟨(b.retained drop).idxOf x,(pruneLength hd).symm ▸ List.idxOf_lt_length_of_mem hx⟩

@[simp] theorem source_compact {drop x : b.Node} (hd : drop ≠ 0)
    (hx : x ∈ b.retained drop) : source hd (compact hd hx) = x := by
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)

theorem source_inj {drop : b.Node} (hd : drop ≠ 0) {x y : b.Pruned drop}
    (he : source hd x = source hd y) : x = y :=
  Fin.ext ((retained_nodup drop).eq_of_getElem_eq _ _ he)

private theorem source_lt {drop : b.Node} (hd : drop ≠ 0) {x y : b.Pruned drop}
    (h : x.val < y.val) : (source hd x).val < (source hd y).val :=
  (retained_sorted drop).rel_getElem_of_lt _ _ h

private theorem compact_lt {drop : b.Node} (hd : drop ≠ 0) {x y : b.Pruned drop}
    (h : (source hd x).val < (source hd y).val) : x.val < y.val := by
  by_cases hlt : x.val < y.val
  · exact hlt
  · have hle : y.val ≤ x.val := by omega
    rcases Nat.lt_or_eq_of_le hle with hr | hr
    · exact (Nat.lt_asymm h (source_lt hd hr)).elim
    · have e : x = y := Fin.ext hr.symm
      exact (Nat.lt_irrefl _ (e ▸ h)).elim

theorem source_root {drop : b.Node} (hd : drop ≠ 0) :
    source hd 0 = 0 := by
  let root := compact hd (retained_root hd)
  have he : source hd root = 0 := source_compact hd _
  by_cases hzero : root = 0
  · exact hzero ▸ he
  · have hn : root.val ≠ 0 := fun e => hzero (Fin.ext e)
    have hlt := source_lt hd (x := 0) (y := root) (by change 0 < root.val; omega)
    rw [he] at hlt
    exact (Nat.not_lt_zero _ hlt).elim

private theorem source_nonroot {drop : b.Node} (hd : drop ≠ 0) {x : b.Pruned drop}
    (hx : x ≠ 0) : source hd x ≠ 0 :=
  fun e => hx (source_inj hd (e.trans (source_root hd).symm))

def compactParent {drop : b.Node} (hd : drop ≠ 0) (x : b.Pruned drop) :
    b.Pruned drop :=
  if hx : x = 0 then 0
  else compact hd (retained_parent (source_mem hd x) (source_nonroot hd hx))

theorem compactParent_source {drop : b.Node} (hd : drop ≠ 0) {x : b.Pruned drop}
    (hx : x ≠ 0) : source hd (compactParent hd x) = b.parent (source hd x) := by
  simp [compactParent,hx]

/-- A merge reindexes surviving nodes. The discarded node itself maps to
the survivor so its explicit inequalities can be transported. -/
def siblingIndex {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) (x : b.Node) : Option (b.Pruned drop) :=
  if x = drop then some (compact hd hk)
  else if hx : x ∈ b.retained drop then some (compact hd hx) else none

theorem siblingIndex_src {keep drop : b.Node} (hd : drop ≠ 0) (hk : keep ∈ b.retained drop)
    {x : b.Node} {y : b.Pruned drop} (hy : siblingIndex hd hk x = some y) :
    source hd y = if x = drop then keep else x := by
  unfold siblingIndex at hy
  by_cases he : x = drop
  · simp only [he,↓reduceIte,Option.some.injEq] at hy ⊢
    rw [←hy,source_compact]
  · simp only [he,↓reduceIte] at hy ⊢
    split at hy
    · cases hy
      exact source_compact _ _
    · contradiction

private def siblingPairs {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) : List (b.Pruned drop × b.Pruned drop) :=
  b.unequal.filterMap fun (x,y) =>
    (siblingIndex hd hk x).bind fun a => (siblingIndex hd hk y).map (a, ·)

private theorem siblingPairs_src {keep drop : b.Node} (hd : drop ≠ 0) (hk : keep ∈ b.retained drop)
    {x y : b.Pruned drop} (h : (x,y) ∈ siblingPairs hd hk) :
    ∃ a c, (a,c) ∈ b.unequal ∧
      source hd x = (if a = drop then keep else a) ∧
      source hd y = (if c = drop then keep else c) := by
  obtain ⟨⟨a,c⟩,hm,he⟩ := List.mem_filterMap.mp h
  obtain ⟨j,hj,hend⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨k,hk',hpair⟩ := Option.map_eq_some_iff.mp hend
  cases hpair
  exact ⟨a,c,hm,siblingIndex_src hd hk hj,siblingIndex_src hd hk hk'⟩

def copySiblings {α : Type} {drop : b.Node} (hd : drop ≠ 0)
    (keep : b.Node) (labels : b.Node → List α) (x : b.Pruned drop) : List α :=
  labels (source hd x) ++ if source hd x = keep then labels drop else []

/-- Merge equal siblings. The dropped subtree is pruned, its incoming
role labels and local labels are carried to the surviving sibling, and the
surviving and redirected inequalities remain sibling pairs. -/
def mergeSiblings (b : BlockedBranch) (keep drop : b.Node)
    (hd : drop ≠ 0) (hk0 : keep ≠ 0) (hkp : b.parent keep = b.parent drop)
    (hk : keep ∈ b.retained drop) : BlockedBranch where
  size := b.pruneSize drop
  parent := compactParent hd
  parent_lt := by
    intro x hx
    apply compact_lt hd
    rw [compactParent_source hd hx]
    exact b.parent_lt _ (source_nonroot hd hx)
  labels := copySiblings hd keep b.labels
  guardLabels := copySiblings hd keep b.guardLabels
  down := copySiblings hd keep b.down
  up := copySiblings hd keep b.up
  loops := copySiblings hd keep b.loops
  unequal := siblingPairs hd hk
  unequal_siblings := by
    intro x y h
    obtain ⟨a,c,hu,ha,hc⟩ := siblingPairs_src hd hk h
    obtain ⟨ha0,hc0,he⟩ := b.unequal_siblings a c hu
    have eq (x : b.Pruned drop) (a : b.Node) (ha0 : a ≠ 0)
        (ha : source hd x = if a = drop then keep else a) :
        x ≠ 0 ∧ source hd (compactParent hd x) = b.parent a := by
      by_cases he : a = drop
      · have hs : source hd x = keep := by simpa only [he,↓reduceIte] using ha
        have hx : x ≠ 0 := fun en => hk0 (hs.symm.trans (en ▸ source_root hd))
        exact ⟨hx,(compactParent_source hd hx).trans (by rw [hs,hkp,he])⟩
      · have hs : source hd x = a := by simpa only [he,↓reduceIte] using ha
        have hx : x ≠ 0 := fun en => ha0 (hs.symm.trans (en ▸ source_root hd))
        exact ⟨hx,(compactParent_source hd hx).trans (congrArg b.parent hs)⟩
    obtain ⟨hx,hxe⟩ := eq x a ha0 ha
    obtain ⟨hy,hye⟩ := eq y c hc0 hc
    exact ⟨hx,hy,source_inj hd (hxe.trans (he.trans hye.symm))⟩
  blockedBy := fun _ => none

theorem copySiblings_mem {α : Type} {L : b.Node → List α} {keep drop : b.Node}
    (hd : drop ≠ 0) {x : b.Pruned drop} {a : α} :
    a ∈ copySiblings hd keep L x ↔ a ∈ L (source hd x) ∨
      (source hd x = keep ∧ a ∈ L drop) := by
  by_cases he : source hd x = keep <;> simp [copySiblings,he]

theorem mergeSiblings_within {rank : Rank} {p : Problem} (hw : b.Within rank p)
    {keep drop : b.Node} (hd : drop ≠ 0) (hk0 : keep ≠ 0) (hkp : b.parent keep = b.parent drop)
    (hk : keep ∈ b.retained drop) : (b.mergeSiblings keep drop hd hk0 hkp hk).Within rank p := by
  have copied {α : Type} {L : b.Node → List α} {limit : List α}
      (h : ∀ x, L x ⊆ limit) (x : b.Pruned drop) :
      copySiblings hd keep L x ⊆ limit := by
    intro a ha
    rcases (copySiblings_mem hd).mp ha with he | he
    · exact h _ he
    · exact h drop he.2
  exact ⟨copied hw.labels,copied hw.guards,fun x =>
    ⟨copied (fun a => (hw.roles a).1) x,copied (fun a => (hw.roles a).2.1) x,
     copied (fun a => (hw.roles a).2.2) x⟩⟩


private theorem source_child {keep drop : b.Node} {hd : drop ≠ 0} {hk0 : keep ≠ 0}
    {hkp : b.parent keep = b.parent drop} {hk : keep ∈ b.retained drop} {x y : b.Pruned drop}
    (h : (b.mergeSiblings keep drop hd hk0 hkp hk).Child x y) :
    b.Child (source hd x) (source hd y) := by
  exact ⟨source_nonroot hd h.1,
    (compactParent_source hd h.1).symm.trans (congrArg (source hd) h.2)⟩

private theorem copySiblings_down {keep drop : b.Node} {hd : drop ≠ 0} {hk0 : keep ≠ 0}
    {hkp : b.parent keep = b.parent drop} {hk : keep ∈ b.retained drop} {y : b.Pruned drop}
    {r : OrientedRole} (h : (b.mergeSiblings keep drop hd hk0 hkp hk).Down r y) :
    b.Down r (source hd y) ∨ (source hd y = keep ∧ b.Down r drop) := by
  rcases r with ⟨r,_ | _⟩
  · exact (copySiblings_mem hd).mp h
  · exact (copySiblings_mem hd).mp h

theorem Realizes.mergeSiblings {i : Interpretation datatypeMap} {env : b.Node → i.Object}
    (hr : b.Realizes i env) {keep drop : b.Node} (hd : drop ≠ 0)
    (hk0 : keep ≠ 0) (hkp : b.parent keep = b.parent drop) (hk : keep ∈ b.retained drop)
    (heq : env keep = env drop) :
    (b.mergeSiblings keep drop hd hk0 hkp hk).Realizes i (fun x => env (source hd x)) := by
  constructor
  case labels =>
    intro x c hl
    rcases (copySiblings_mem hd).mp hl with hl | ⟨hx,hl⟩
    · exact hr.labels _ _ hl
    · simpa only [hx,heq] using hr.labels drop c hl
  case guards =>
    intro x g hg
    rcases (copySiblings_mem hd).mp hg with hg | ⟨hx,hg⟩
    · exact hr.guards _ _ hg
    · simpa only [hx,heq] using hr.guards drop g hg
  case unequal =>
    intro x y h
    obtain ⟨a,c,hu,ha,hc⟩ := siblingPairs_src hd hk h
    have env_same (x : b.Pruned drop) (a : b.Node)
        (ha : source hd x = if a = drop then keep else a) : env (source hd x) = env a := by
      by_cases h : a = drop <;> simp [ha,h,heq]
    simpa only [env_same x a ha,env_same y c hc] using hr.unequal a c hu
  case edges =>
    intro r x y h
    have downCase (s : OrientedRole) (a c : b.Pruned drop)
        (hc : (b.mergeSiblings keep drop hd hk0 hkp hk).Child a c)
        (he : (b.mergeSiblings keep drop hd hk0 hkp hk).Down s c) :
        holdsOriented i s (env (source hd a)) (env (source hd c)) := by
      have hsrc := source_child hc
      rcases copySiblings_down he with he | ⟨hkeep,he⟩
      · exact hr.edges s _ _ ((edge_child_iff hsrc).mpr he)
      · have hdrop : b.Child (source hd a) drop := ⟨hd,hkp.symm.trans (hkeep ▸ hsrc.2)⟩
        simpa only [hkeep,heq] using hr.edges s (source hd a) drop ((edge_child_iff hdrop).mpr he)
    rcases h with ⟨h,he⟩ | ⟨hc,he⟩ | ⟨hc,he⟩
    · subst y
      rcases (copySiblings_mem hd).mp he with he | ⟨hx,he⟩
      · exact hr.edges r _ _ ((edge_loop_iff b r _).mpr he)
      · simpa only [hx,heq] using hr.edges r drop drop ((edge_loop_iff b r _).mpr he)
    · exact downCase r x y hc he
    · exact (orientation_flip i r _ _).mp (downCase (converse r) y x hc he)

theorem retained_sibling {keep drop : b.Node} (hk0 : keep ≠ 0) (hd0 : drop ≠ 0)
    (hneq : keep ≠ drop) (hpar : b.parent keep = b.parent drop) :
    keep ∈ b.retained drop := by
  refine mem_retained.mpr ⟨hneq,?_⟩
  intro h
  rcases (Anc.child_iff ⟨hk0,rfl⟩).mp h with h | h
  · have he : b.parent drop = drop := hpar.symm.trans h.symm
    have hlt := b.parent_lt drop hd0
    rw [he] at hlt
    exact Nat.lt_irrefl _ hlt
  · have hlt := h.lt
    rw [hpar] at hlt
    exact Nat.lt_asymm hlt (b.parent_lt drop hd0)


def MergeRequired.witnesses (m : b.MergeRequired) : List b.Node :=
  ((List.finRange (b.size+1)).filter (fun y => decide
      (b.Edge m.role m.node y ∧ m.filler ∈ b.labels y))).take (m.limit + 1)

private theorem MergeRequired.witnesses_spec (m : b.MergeRequired) :
    m.witnesses.length = m.limit + 1 ∧ m.witnesses.Nodup ∧
      ∀ y ∈ m.witnesses, b.Edge m.role m.node y ∧ m.filler ∈ b.labels y := by
  refine ⟨?_, ((List.nodup_finRange _).filter _).sublist (List.take_sublist ..),?_⟩
  · rw [MergeRequired.witnesses,List.length_take]
    exact Nat.min_eq_left m.over
  · intro y hy
    have hh := (List.take_sublist ..).subset hy
    exact of_decide_eq_true (List.mem_filter.mp hh).2

def MergeRequired.pairs (m : b.MergeRequired) : List (b.Node × b.Node) :=
  m.witnesses.flatMap fun x =>
    (m.witnesses.filter fun y => x != y && !b.unequal.contains (x,y) &&
      !b.unequal.contains (y,x)).map (x, ·)

theorem MergeRequired.pair_mem {m : b.MergeRequired} {x y : b.Node} :
    (x,y) ∈ m.pairs ↔ x ∈ m.witnesses ∧ y ∈ m.witnesses ∧
      x ≠ y ∧ (x,y) ∉ b.unequal ∧ (y,x) ∉ b.unequal := by
  constructor
  · intro hp
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨c,hc,he⟩ := List.mem_map.mp hp
    cases he
    have ⟨hc,hh⟩ := List.mem_filter.mp hc
    simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',contains_false] at hh
    exact ⟨ha,hc,hh.1.1,hh.1.2,hh.2⟩
  · rintro ⟨hx,hy,hn,hxy,hyx⟩
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,
      List.mem_filter.mpr ⟨hy,by simp [hn,hxy,hyx]⟩,rfl⟩⟩

private theorem MergeRequired.equal_pair {i : Interpretation datatypeMap} {env : b.Node → i.Object}
    (m : b.MergeRequired) (he : b.Realizes i env) :
    ∃ q ∈ m.pairs, env q.1 = env q.2 := by
  obtain ⟨hlen,hnodup,hq⟩ := m.witnesses_spec
  obtain ⟨x,hx,y,hy,hne,heq⟩ := maximum_collision he m.label hlen hnodup hq
  exact ⟨(x,y),m.pair_mem.mpr ⟨hx,hy,hne,
    fun hh => he.unequal x y hh heq, fun hh => he.unequal y x hh heq.symm⟩,heq⟩

abbrev SiblingPair (b : BlockedBranch) (q : b.Node × b.Node) : Prop :=
  q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ b.parent q.1 = b.parent q.2

instance (q : b.Node × b.Node) : Decidable (b.SiblingPair q) := by
  unfold SiblingPair
  infer_instance

def AncestorMergeShape (b : BlockedBranch) (keep drop : b.Node) : Prop :=
  b.Child keep drop ∨ b.Child keep (b.parent drop)

theorem ancestor_retained {keep drop : b.Node} (_hd : drop ≠ 0)
    (h : b.Anc keep drop) : keep ∈ b.retained drop := by
  refine mem_retained.mpr ⟨?_,?_⟩
  · intro e
    exact Nat.lt_irrefl _ (e ▸ h.lt)
  · exact fun h' => Nat.lt_asymm h.lt h'.lt

theorem mergeShape_anc {keep drop : b.Node} (hd : drop ≠ 0)
    (h : b.AncestorMergeShape keep drop) : b.Anc keep drop :=
  h.elim Anc.parent (fun h => .step (.parent h) ⟨hd,rfl⟩)

def transportedPairs {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) (xs : List (b.Node × b.Node)) :
    List (b.Pruned drop × b.Pruned drop) :=
  xs.filterMap fun (x,y) =>
    (siblingIndex hd hk x).bind fun a => (siblingIndex hd hk y).map (a, ·)

private theorem transported_src {keep drop : b.Node} (hd : drop ≠ 0)
    (hk : keep ∈ b.retained drop) {xs : List (b.Node × b.Node)} {x y : b.Pruned drop}
    (hm : (x,y) ∈ transportedPairs hd hk xs) :
    ∃ a c, (a,c) ∈ xs ∧ source hd x = (if a = drop then keep else a) ∧
      source hd y = (if c = drop then keep else c) := by
  obtain ⟨⟨a,c⟩,hm,he⟩ := List.mem_filterMap.mp hm
  obtain ⟨q,hq,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨r,hr,he⟩ := Option.map_eq_some_iff.mp he
  cases he
  exact ⟨a,c,hm,siblingIndex_src hd hk hq,siblingIndex_src hd hk hr⟩

def compactSiblings {drop : b.Node} (hd : drop ≠ 0)
    (x y : b.Pruned drop) : Bool :=
  decide (x ≠ 0 ∧ y ≠ 0 ∧ compactParent hd x = compactParent hd y)

private def ancestorDown {drop : b.Node} (hd : drop ≠ 0) (keep : b.Node)
    (x : b.Pruned drop) : List IRI :=
  b.down (source hd x) ++
    if source hd x = b.parent drop ∧ source hd x ≠ keep then b.up drop else []

private def ancestorUp {drop : b.Node} (hd : drop ≠ 0) (keep : b.Node)
    (x : b.Pruned drop) : List IRI :=
  b.up (source hd x) ++
    if source hd x = b.parent drop ∧ source hd x ≠ keep then b.down drop else []

private def ancestorLoops {drop : b.Node} (hd : drop ≠ 0) (keep : b.Node)
    (x : b.Pruned drop) : List IRI :=
  copySiblings hd keep b.loops x ++
    if source hd x = keep ∧ b.parent drop = keep then b.down drop ++ b.up drop else []

private def ancestorTree (s : ConstrainedTree) (keep drop : s.tree.Node) (hd : drop ≠ 0)
    (hk : keep ∈ s.tree.retained drop) : BlockedBranch :=
  let pairs := transportedPairs hd hk (s.tree.unequal ++ s.extraUnequal)
  { size := s.tree.pruneSize drop
    parent := compactParent hd
    parent_lt := by
      intro x hx
      apply compact_lt hd
      rw [compactParent_source hd hx]
      exact s.tree.parent_lt _ (source_nonroot hd hx)
    labels := copySiblings hd keep s.tree.labels
    guardLabels := copySiblings hd keep s.tree.guardLabels
    down := ancestorDown hd keep
    up := ancestorUp hd keep
    loops := ancestorLoops hd keep
    unequal := pairs.filter fun q => compactSiblings hd q.1 q.2
    unequal_siblings := fun _ _ h => of_decide_eq_true (List.mem_filter.mp h).2
    blockedBy := fun _ => none }

/-- Prune the descendants of the discarded node and move the incident edge.
A parent merge makes that edge a loop. A grandparent merge folds it onto
the edge above the old parent and reverses its orientation. -/
def mergeAncestor (s : ConstrainedTree) (keep drop : s.tree.Node) (hd : drop ≠ 0)
    (shape : s.tree.AncestorMergeShape keep drop) : ConstrainedTree :=
  let hk := ancestor_retained hd (mergeShape_anc hd shape)
  { tree := ancestorTree s keep drop hd hk
    extraUnequal := (transportedPairs hd hk (s.tree.unequal ++ s.extraUnequal)).filter
      (fun q => !compactSiblings hd q.1 q.2) }

theorem mem_extra_when {α : Type} {a : α} {xs ys : List α}
    (g : Prop) [Decidable g] :
    a ∈ xs ++ (if g then ys else []) ↔ a ∈ xs ∨ (g ∧ a ∈ ys) := by
  by_cases h : g <;> simp [h]

theorem ConstrainedTree.Realizes.mergeAncestor {s : ConstrainedTree} {i : Interpretation datatypeMap}
    {env : s.tree.Node → i.Object} (hr : s.Realizes i env) {keep drop : s.tree.Node}
    (hd : drop ≠ 0) (shape : s.tree.AncestorMergeShape keep drop) (heq : env keep = env drop) :
    (mergeAncestor s keep drop hd shape).Realizes i (fun x => env (source hd x)) := by
  let b := s.tree
  have hk := ancestor_retained hd (mergeShape_anc hd shape)
  have keepUnequal (x y : b.Pruned drop)
      (h : (x,y) ∈ transportedPairs hd hk (b.unequal ++ s.extraUnequal)) :
      env (source hd x) ≠ env (source hd y) := by
    obtain ⟨a,c,h,ha,hc⟩ := transported_src hd hk h
    have mapped (z : b.Pruned drop) (u : b.Node)
        (h : source hd z = if u = drop then keep else u) : env (source hd z) = env u := by
      by_cases hne : u = drop <;> simp [h,hne,heq]
    rw [mapped x a ha,mapped y c hc]
    exact (List.mem_append.mp h).elim (hr.1.unequal a c) (hr.2 a c)
  refine ⟨?_,fun x y h => keepUnequal x y (List.mem_filter.mp h).1⟩
  constructor
  case labels =>
    intro x c hc
    rcases (copySiblings_mem hd).mp hc with h | ⟨hx,h⟩
    · exact hr.1.labels _ _ h
    · simpa only [hx,heq] using hr.1.labels drop c h
  case guards =>
    intro x g hg
    rcases (copySiblings_mem hd).mp hg with h | ⟨hx,h⟩
    · exact hr.1.guards _ _ h
    · simpa only [hx,heq] using hr.1.guards drop g h
  case unequal =>
    intro x y h
    exact keepUnequal x y (List.mem_filter.mp h).1
  case edges =>
    intro r x y h
    have childCase (r : OrientedRole) (a y : b.Pruned drop)
        (hc : (ancestorTree s keep drop hd hk).Child a y)
        (he : (ancestorTree s keep drop hd hk).Down r y) :
        holdsOriented i r (env (source hd a)) (env (source hd y)) := by
      have hc' : b.Child (source hd a) (source hd y) := ⟨source_nonroot hd hc.1,
        (compactParent_source hd hc.1).symm.trans (congrArg (source hd) hc.2)⟩
      have hor : b.Down r (source hd y) ∨
          ((source hd y = b.parent drop ∧ source hd y ≠ keep) ∧ b.Down (converse r) drop) := by
        rcases r with ⟨r,_ | _⟩
        · exact (mem_extra_when _).mp he
        · exact (mem_extra_when _).mp he
      rcases hor with he | ⟨⟨hy,hne⟩,he⟩
      · exact hr.1.edges _ _ _ ((edge_child_iff hc').mpr he)
      · have ha : source hd a = keep := by
          rcases shape with shape | shape
          · exact (hne (hy.trans shape.2)).elim
          · exact hc'.2.symm.trans ((congrArg b.parent hy).trans shape.2)
        have hdrop : b.Child (source hd y) drop := ⟨hd,hy.symm⟩
        rw [ha,heq]
        exact (orientation_flip i r _ _).mp
          (hr.1.edges (converse r) _ _ ((edge_child_iff hdrop).mpr he))
    rcases h with ⟨h,hl⟩ | ⟨hc,he⟩ | ⟨hc,he⟩
    · subst y
      have hlocal : r.1 ∈ copySiblings hd keep b.loops x ∨
          ((source hd x = keep ∧ b.parent drop = keep) ∧ r.1 ∈ b.down drop ++ b.up drop) :=
        (mem_extra_when _).mp hl
      rcases hlocal with he | ⟨⟨hx,hpar⟩,he⟩
      · rcases (copySiblings_mem hd).mp he with he | ⟨hx,he⟩
        · exact hr.1.edges _ _ _ ((edge_loop_iff b r _).mpr he)
        · simpa only [hx,heq] using hr.1.edges r drop drop ((edge_loop_iff b r _).mpr he)
      · have hc : b.Child keep drop := ⟨hd,hpar⟩
        rcases List.mem_append.mp he with he | he
        · have hf := hr.1.edges (r.1,false) keep drop ((edge_child_iff hc).mpr he)
          rw [←heq] at hf
          rw [hx]
          rcases r with ⟨r,_ | _⟩ <;> exact hf
        · have hu := hr.1.edges (r.1,true) keep drop ((edge_child_iff hc).mpr he)
          rw [←heq] at hu
          rw [hx]
          rcases r with ⟨r,_ | _⟩ <;> exact hu
    · exact childCase r x y hc he
    · exact (orientation_flip i r _ _).mp (childCase (converse r) y x hc he)


private theorem mergeAncestor_within {s : ConstrainedTree} {p : Problem} {rank : Rank}
    (hw : s.tree.Within rank p) {keep drop : s.tree.Node} (hd : drop ≠ 0)
    (shape : s.tree.AncestorMergeShape keep drop) :
    (mergeAncestor s keep drop hd shape).tree.Within rank p := by
  constructor
  · intro x c h
    exact ((copySiblings_mem hd).mp h).elim (fun h => hw.labels _ h) (fun h => hw.labels drop h.2)
  · intro x g h
    exact ((copySiblings_mem hd).mp h).elim (fun h => hw.guards _ h) (fun h => hw.guards drop h.2)
  · intro x
    refine ⟨?_,?_,?_⟩
    · intro r h
      exact ((mem_extra_when _).mp h).elim (fun h => (hw.roles _).1 h) (fun h => (hw.roles drop).2.1 h.2)
    · intro r h
      exact ((mem_extra_when _).mp h).elim (fun h => (hw.roles _).2.1 h) (fun h => (hw.roles drop).1 h.2)
    · intro r h
      rcases (mem_extra_when _).mp h with h | ⟨_,h⟩
      · exact ((copySiblings_mem hd).mp h).elim (fun h => (hw.roles _).2.2 h)
          (fun h => (hw.roles drop).2.2 h.2)
      · exact (List.mem_append.mp h).elim (fun h => (hw.roles drop).1 h) (fun h => (hw.roles drop).2.1 h)

def mergeWithSibling (s : ConstrainedTree) (keep drop : s.tree.Node)
    (shape : s.tree.SiblingPair (keep,drop)) (hn : keep ≠ drop) : ConstrainedTree :=
  let hk := retained_sibling shape.1 shape.2.1 hn shape.2.2
  { tree := s.tree.mergeSiblings keep drop shape.2.1 shape.1 shape.2.2 hk
    extraUnequal := transportedPairs shape.2.1 hk s.extraUnequal }

private theorem mergeWithSibling_realizes {s : ConstrainedTree} {i : Interpretation datatypeMap}
    {env : s.tree.Node → i.Object} (hr : s.Realizes i env) {keep drop : s.tree.Node}
    (shape : s.tree.SiblingPair (keep,drop)) (hn : keep ≠ drop) (he : env keep = env drop) :
    (mergeWithSibling s keep drop shape hn).Realizes i (fun x => env (source shape.2.1 x)) := by
  let hk := retained_sibling shape.1 shape.2.1 hn shape.2.2
  refine ⟨hr.1.mergeSiblings shape.2.1 shape.1 shape.2.2 hk he,?_⟩
  intro a c h
  obtain ⟨x,y,hm,hx,hy⟩ := transported_src shape.2.1 hk h
  change env (source shape.2.1 a) ≠ env (source shape.2.1 c)
  rw [hx,hy]
  have same (z : s.tree.Node) : env (if z = drop then keep else z) = env z := by
    by_cases hz : z = drop <;> simp [hz,he]
  simpa only [same] using hr.2 x y hm

private theorem merge_geometry {x y z : b.Node} (hy : b.Local x y) (hz : b.Local x z)
    (hne : y ≠ z) :
    b.SiblingPair (y,z) ∨ (z ≠ 0 ∧ b.AncestorMergeShape y z) ∨
      (y ≠ 0 ∧ b.AncestorMergeShape z y) := by
  rcases hy with rfl | hy | hy <;> rcases hz with rfl | hz | hz
  · exact (hne rfl).elim
  · exact .inr (.inl ⟨hz.1,.inl hz⟩)
  · exact .inr (.inr ⟨hz.1,.inl hz⟩)
  · exact .inr (.inr ⟨hy.1,.inl hy⟩)
  · exact .inl ⟨hy.1,hz.1,hy.2.trans hz.2.symm⟩
  · exact .inr (.inr ⟨hy.1,.inr (hy.2.symm ▸ hz)⟩)
  · exact .inr (.inl ⟨hy.1,.inl hy⟩)
  · exact .inr (.inl ⟨hz.1,.inr (hz.2.symm ▸ hy)⟩)
  · exact (hne (hy.2.symm.trans hz.2)).elim

instance (keep drop : b.Node) : Decidable (b.AncestorMergeShape keep drop) := by
  unfold AncestorMergeShape
  infer_instance

def mergeLocalPair (s : ConstrainedTree) (keep drop : s.tree.Node) (hn : keep ≠ drop)
    (hg : s.tree.SiblingPair (keep,drop) ∨ (drop ≠ 0 ∧ s.tree.AncestorMergeShape keep drop) ∨
      (keep ≠ 0 ∧ s.tree.AncestorMergeShape drop keep)) : ConstrainedTree :=
  if hs : s.tree.SiblingPair (keep,drop) then mergeWithSibling s keep drop hs hn
  else if ha : drop ≠ 0 ∧ s.tree.AncestorMergeShape keep drop then mergeAncestor s keep drop ha.1 ha.2
  else
    have rev := (hg.resolve_left hs).resolve_left ha
    mergeAncestor s drop keep rev.1 rev.2

theorem mergeLocalPair_realizes {s : ConstrainedTree} {i : Interpretation datatypeMap}
    {env : s.tree.Node → i.Object} (hr : s.Realizes i env) {keep drop : s.tree.Node} {hn hg}
    (h : env keep = env drop) :
    ∃ env', (mergeLocalPair s keep drop hn hg).Realizes i env' := by
  by_cases hs : s.tree.SiblingPair (keep,drop)
  · rw [mergeLocalPair,dite_eq_left hs]
    exact ⟨_,mergeWithSibling_realizes hr hs hn h⟩
  · rw [mergeLocalPair,dite_eq_right hs]
    by_cases ha : drop ≠ 0 ∧ s.tree.AncestorMergeShape keep drop
    · rw [dite_eq_left ha]
      exact ⟨_,hr.mergeAncestor ha.1 ha.2 h⟩
    · rw [dite_eq_right ha]
      exact ⟨_,hr.mergeAncestor _ _ h.symm⟩

theorem mergeLocalPair_within {s : ConstrainedTree} {p : Problem} {rank : Rank}
    (hw : s.tree.Within rank p) {keep drop : s.tree.Node} {hn hg} :
    (mergeLocalPair s keep drop hn hg).tree.Within rank p := by
  unfold mergeLocalPair
  split
  · rename_i hs
    exact mergeSiblings_within hw hs.2.1 hs.1 hs.2.2 _
  · split <;> exact mergeAncestor_within hw _ _

theorem mergeLocalPair_root {s : ConstrainedTree} {p : Problem}
    (hw : p.root ∈ s.tree.labels 0) {keep drop : s.tree.Node} {hn hg} :
    p.root ∈ (mergeLocalPair s keep drop hn hg).tree.labels 0 := by
  by_cases hs : s.tree.SiblingPair (keep,drop)
  · rw [mergeLocalPair,dite_eq_left hs]
    exact (copySiblings_mem hs.2.1).mpr (.inl ((source_root hs.2.1).symm ▸ hw))
  · rw [mergeLocalPair,dite_eq_right hs]
    by_cases ha : drop ≠ 0 ∧ s.tree.AncestorMergeShape keep drop
    · rw [dite_eq_left ha]
      exact (copySiblings_mem ha.1).mpr (.inl ((source_root ha.1).symm ▸ hw))
    · rw [dite_eq_right ha]
      exact (copySiblings_mem _).mpr (.inl ((source_root _).symm ▸ hw))

def MergeRequired.constrainedPairs (s : ConstrainedTree) (m : s.tree.MergeRequired) :
    List (s.tree.Node × s.tree.Node) :=
  m.pairs.filter fun q => !s.extraUnequal.contains q && !s.extraUnequal.contains (q.2,q.1)

theorem MergeRequired.constrainedEqual {s : ConstrainedTree} (m : s.tree.MergeRequired)
    {i : Interpretation datatypeMap} {env : s.tree.Node → i.Object} (h : s.Realizes i env) :
    ∃ q ∈ m.constrainedPairs s, env q.1 = env q.2 := by
  obtain ⟨q,hq,heq⟩ := m.equal_pair h.1
  have hn₁ : q ∉ s.extraUnequal := fun hneq => h.2 _ _ hneq heq
  have hn₂ : (q.2,q.1) ∉ s.extraUnequal := fun hneq => h.2 _ _ hneq heq.symm
  exact ⟨q,List.mem_filter.mpr ⟨hq,by simp [hn₁,hn₂]⟩,heq⟩

def MergeRequired.alternative (s : ConstrainedTree) (m : s.tree.MergeRequired)
    (q : {x // x ∈ m.constrainedPairs s}) : ConstrainedTree :=
  let spec := m.pair_mem.mp (List.mem_filter.mp q.property).1
  let quals := m.witnesses_spec.2.2
  mergeLocalPair s q.val.1 q.val.2 spec.2.2.1
    (merge_geometry (quals _ spec.1).1.local (quals _ spec.2.1).1.local spec.2.2.1)


end BlockedBranch
end Sabrina.OWL2.SROIQD.Termination
