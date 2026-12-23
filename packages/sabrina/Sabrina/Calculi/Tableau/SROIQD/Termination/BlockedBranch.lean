import Sabrina.Calculi.Tableau.SROIQD.Termination.Automata
import Sabrina.Calculi.Tableau.SROIQD.CoreCompleteness

namespace Sabrina.OWL2.SROIQD

open Sabrina.RoleChains (Rank checkRegular)

def Concept.isSRIQ : Concept → Bool
  | .top | .bottom => true
  | .lit a _ => isCoreClassIRI a
  | .self r _ => isCoreObjPropIRI r.1
  | .conj a b | .disj a b => a.isSRIQ && b.isSRIQ
  | .some r c | .all r c | .min _ r c | .max _ r c => isCoreObjPropIRI r.1 && c.isSRIQ
  | _ => false

/-- The root is the sole designated object. All ABox and concrete data fields
are empty, and no concept contains an individual name. -/
def Problem.isSRIQ (p : Problem) (rank : Rank) : Bool :=
  p.root.isSRIQ && p.tbox.all (fun q => q.sub.isSRIQ && q.sup.isSRIQ) &&
  p.rules.all (fun (r,s) => isCoreObjPropIRI r.1 && isCoreObjPropIRI s.1) &&
  p.chains.all (fun c => isCoreObjPropIRI c.head && c.bodyNames.all isCoreObjPropIRI) &&
  p.chars.reflexive.all isCoreObjPropIRI && p.chars.irreflexive.all isCoreObjPropIRI &&
  p.chars.asymmetric.all isCoreObjPropIRI &&
  p.chars.disjoint.all (fun (r,s) => isCoreObjPropIRI r.1 && isCoreObjPropIRI s.1) &&
  p.subData.isEmpty && p.disjointData.isEmpty && p.funcData.isEmpty && p.dataRanges.isEmpty &&
  p.keys.isEmpty && p.classAssertions.isEmpty && p.objAssertions.isEmpty &&
  p.negObjAssertions.isEmpty && p.sameInds.isEmpty && p.diffInds.isEmpty &&
  p.dataAssertions.isEmpty && p.negDataAssertions.isEmpty &&
  p.checkSimple && checkRegular rank p.rules p.chains

structure Problem.SRIQInput (rank : Rank) (p : Problem) : Prop where
  root : p.root.isSRIQ = true
  tbox : ∀ q ∈ p.tbox, q.sub.isSRIQ = true ∧ q.sup.isSRIQ = true
  rules : ∀ q ∈ p.rules, isCoreObjPropIRI q.1.1 = true ∧ isCoreObjPropIRI q.2.1 = true
  chains : ∀ c ∈ p.chains, isCoreObjPropIRI c.head = true ∧ ∀ r ∈ c.bodyNames, isCoreObjPropIRI r = true
  reflexive : ∀ r ∈ p.chars.reflexive, isCoreObjPropIRI r = true
  irreflexive : ∀ r ∈ p.chars.irreflexive, isCoreObjPropIRI r = true
  asymmetric : ∀ r ∈ p.chars.asymmetric, isCoreObjPropIRI r = true
  disjoint : ∀ q ∈ p.chars.disjoint, isCoreObjPropIRI q.1.1 = true ∧ isCoreObjPropIRI q.2.1 = true
  subData : p.subData = []
  disjointData : p.disjointData = []
  funcData : p.funcData = []
  dataRanges : p.dataRanges = []
  keys : p.keys = []
  classAssertions : p.classAssertions = []
  objAssertions : p.objAssertions = []
  negObjAssertions : p.negObjAssertions = []
  sameInds : p.sameInds = []
  diffInds : p.diffInds = []
  dataAssertions : p.dataAssertions = []
  negDataAssertions : p.negDataAssertions = []
  simple : p.checkSimple = true
  regular : checkRegular rank p.rules p.chains = true

namespace Termination
open Sabrina.ALC (OrientedRole converse)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

/-- A finite rooted tree in parent-before-child order. Edge labels are stored
on the child, with separate sets for each direction. -/
structure BlockedBranch where
  size : Nat
  parent : Fin (size + 1) → Fin (size + 1)
  parent_lt : ∀ x, x ≠ 0 → (parent x).val < x.val
  labels : Fin (size + 1) → List Concept
  guardLabels : Fin (size + 1) → List Guard
  down : Fin (size + 1) → List IRI
  up : Fin (size + 1) → List IRI
  loops : Fin (size + 1) → List IRI
  unequal : List (Fin (size + 1) × Fin (size + 1))
  unequal_siblings : ∀ x y, (x,y) ∈ unequal →
    x ≠ 0 ∧ y ≠ 0 ∧ parent x = parent y
  blockedBy : Fin (size + 1) → Option (Fin (size + 1))

namespace BlockedBranch

abbrev Node (b : BlockedBranch) := Fin (b.size + 1)

def Child (b : BlockedBranch) (x y : b.Node) : Prop := y ≠ 0 ∧ b.parent y = x

inductive Anc (b : BlockedBranch) : b.Node → b.Node → Prop where
  | parent {x y} : b.Child x y → Anc b x y
  | step {a x y} : Anc b a x → b.Child x y → Anc b a y

def DirectlyBlocked (b : BlockedBranch) (x : b.Node) : Prop := (b.blockedBy x).isSome

def IndirectlyBlocked (b : BlockedBranch) (x : b.Node) : Prop :=
  ∃ a, b.Anc a x ∧ b.DirectlyBlocked a

def Unblocked (b : BlockedBranch) (x : b.Node) : Prop :=
  b.blockedBy x = none ∧ ¬ b.IndirectlyBlocked x

def target (b : BlockedBranch) (x : b.Node) : b.Node := (b.blockedBy x).getD x

def Down (b : BlockedBranch) (r : OrientedRole) (y : b.Node) : Prop :=
  r.1 ∈ if r.2 then b.up y else b.down y

def Edge (b : BlockedBranch) (r : OrientedRole) (x y : b.Node) : Prop :=
  (x = y ∧ r.1 ∈ b.loops x) ∨
    (b.Child x y ∧ b.Down r y) ∨ (b.Child y x ∧ b.Down (converse r) x)

/-- Pairwise blocking compares both endpoints and both directions of the
incoming tree edge. Membership equality makes label order immaterial. -/
structure PairMatch (b : BlockedBranch) (x y : b.Node) : Prop where
  parentLabels : ∀ c, c ∈ b.labels (b.parent x) ↔ c ∈ b.labels (b.parent y)
  labels : ∀ c, c ∈ b.labels x ↔ c ∈ b.labels y
  parentGuards : ∀ g, g ∈ b.guardLabels (b.parent x) ↔ g ∈ b.guardLabels (b.parent y)
  guards : ∀ g, g ∈ b.guardLabels x ↔ g ∈ b.guardLabels y
  roles : ∀ r, b.Down r x ↔ b.Down r y

structure BlockingValid (b : BlockedBranch) : Prop where
  blocker : ∀ x y, b.blockedBy x = some y →
    b.Anc y x ∧ y ≠ 0 ∧ b.Unblocked y ∧ ¬ b.IndirectlyBlocked x ∧ b.PairMatch x y

structure BlockedClashFree (b : BlockedBranch) (p : Problem) : Prop where
  bottom : ∀ x, .bottom ∉ b.labels x
  literal : ∀ x a, .lit a true ∈ b.labels x → .lit a false ∉ b.labels x
  unequal : ∀ x, (x,x) ∉ b.unequal
  irreflexive : ∀ r ∈ p.chars.irreflexive, ∀ x, ¬ b.Edge (r,false) x x
  asymmetric : ∀ r ∈ p.chars.asymmetric, ∀ x y, b.Edge (r,false) x y → ¬ b.Edge (r,false) y x
  disjoint : ∀ q ∈ p.chars.disjoint, ∀ x y, ¬ (b.Edge q.1 x y ∧ b.Edge q.2 x y)
  selfNeg : ∀ x r, .self r false ∈ b.labels x → ¬ b.Edge r x x

structure BlockedSaturated (b : BlockedBranch) (rank : Rank) (p : Problem) : Prop where
  blocking : b.BlockingValid
  root : p.root ∈ b.labels 0
  conj : ∀ x, b.Unblocked x → ∀ a c, .conj a c ∈ b.labels x →
    a ∈ b.labels x ∧ c ∈ b.labels x
  disj : ∀ x, b.Unblocked x → ∀ a c, .disj a c ∈ b.labels x →
    a ∈ b.labels x ∨ c ∈ b.labels x
  some : ∀ x, b.Unblocked x → ∀ r c, .some r c ∈ b.labels x →
    ∃ y, b.Edge r x y ∧ c ∈ b.labels y
  min : ∀ x, b.Unblocked x → ∀ n r c, .min n r c ∈ b.labels x →
    AtLeast n (fun y => b.Edge r x y ∧ c ∈ b.labels y)
  maxQual : ∀ x, b.Unblocked x → ∀ n r c, .max n r c ∈ b.labels x → ∀ y, b.Edge r x y →
    c ∈ b.labels y ∨ c.dual ∈ b.labels y
  maxBound : ∀ x, b.Unblocked x → ∀ n r c, .max n r c ∈ b.labels x →
    ¬ AtLeast (n+1) (fun y => b.Edge r x y ∧ c ∈ b.labels y)
  selfPos : ∀ x, b.Unblocked x → ∀ r, .self r true ∈ b.labels x → b.Edge r x x
  tbox : ∀ q ∈ p.tbox, ∀ x, b.Unblocked x → q.sub.dual ∈ b.labels x ∨ q.sup ∈ b.labels x
  rules : ∀ q ∈ p.rules, ∀ x y, b.Edge q.1 x y → b.Edge q.2 x y
  reflexive : ∀ r ∈ p.chars.reflexive, ∀ x, b.Edge (r,false) x x
  guardStart : ∀ x, b.Unblocked x → ∀ r c, .all r c ∈ b.labels x →
    (⟨roleLanguage rank p r,c⟩ : Guard) ∈ b.guardLabels x
  guardStep : ∀ x y r, b.Edge r x y → ∀ g ∈ b.guardLabels x, ∀ k ∈ g.advance r,
    k ∈ b.guardLabels y
  guardAccept : ∀ x, ∀ g ∈ b.guardLabels x, g.state.nullable = true → g.filler ∈ b.labels x

end BlockedBranch
end Termination
end Sabrina.OWL2.SROIQD
