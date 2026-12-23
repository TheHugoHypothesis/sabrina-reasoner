import Sabrina.Calculi.Tableau.SROIQD.ConceptDedup
import Sabrina.Calculi.Tableau.SROIQD.Termination.Automata
import Sabrina.Calculi.Tableau.SROIQD.Termination.DataCSP
import Sabrina.Semantics.SROIQD.ConceptHash
import Std.Data.HashSet.Lemmas

/-!
Forest representation, pairwise blocking, finite closure, and saturation
conditions for full cyclic `SROIQ(D)` (TBox, RBox with regular role chains,
inverse roles, qualified number restrictions, nominals, ABoxes, concrete
datatypes, and mixed object+data `HasKey` axioms).
-/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole converse)
open Sabrina.RoleChains (Rank checkRegular)
open Sabrina.OWL2.Datatypes (datatypeMap decodeLiteral)

/-- Positive named conjuncts of a concept, other than `owl:Thing`. If one of them is
    absent from a node's label, the unraveled model makes the concept false there, so a
    TBox inclusion with this left-hand side needs no rule at that node (lazy unfolding). -/
def Concept.lazyTriggers : Concept → List IRI
  | .lit a true => if a = Sabrina.OWL2.thing then [] else [a]
  | .conj c d => c.lazyTriggers ++ d.lazyTriggers
  | _ => []

def Concept.isSROIQ : Concept → Bool
  | .top | .bottom => true
  | .lit a _ => isCoreClassIRI a
  | .nom _ _ => true
  | .self r _ => isCoreObjPropIRI r.1
  | .conj a b | .disj a b => a.isSROIQ && b.isSROIQ
  | .some r c | .all r c | .min _ r c | .max _ r c => isCoreObjPropIRI r.1 && c.isSROIQ
  | _ => false

/-- Full object-only `SROIQ` fragment: arbitrary TBox, regular role hierarchy
and role chains, simple counted/characteristic roles, nominals, ABox assertions,
and object-property `HasKey` axioms. -/
def Problem.isSROIQ (p : Problem) (rank : Rank) : Bool :=
  p.root.isSROIQ &&
  p.tbox.all (fun q => q.sub.isSROIQ && q.sup.isSROIQ) &&
  p.rules.all (fun (r, s) => isCoreObjPropIRI r.1 && isCoreObjPropIRI s.1) &&
  p.chains.all (fun c => isCoreObjPropIRI c.head && c.bodyNames.all isCoreObjPropIRI) &&
  p.chars.reflexive.all isCoreObjPropIRI &&
  p.chars.irreflexive.all isCoreObjPropIRI &&
  p.chars.asymmetric.all isCoreObjPropIRI &&
  p.chars.disjoint.all (fun (r, s) => isCoreObjPropIRI r.1 && isCoreObjPropIRI s.1) &&
  p.classAssertions.all (fun (_, c) => c.isSROIQ) &&
  p.objAssertions.all (fun (r, _, _) => isCoreObjPropIRI r) &&
  p.negObjAssertions.all (fun (r, _, _) => isCoreObjPropIRI r) &&
  p.keys.all (fun k => k.cls.isSROIQ && k.objProps.all (fun r => isCoreObjPropIRI r.1) && k.dataProps.isEmpty) &&
  p.subData.isEmpty && p.disjointData.isEmpty && p.funcData.isEmpty && p.dataRanges.isEmpty &&
  p.dataAssertions.isEmpty && p.negDataAssertions.isEmpty &&
  p.checkSimple && checkRegular rank p.rules p.chains

/-- Full `SROIQ(D)` fragment including concrete datatypes (`dataSome`, `dataAll`,
`dataValue`, `dataMin`, `dataMax`), global data property axioms (`subData`,
`disjointData`, `funcData`, `dataRanges`), data ABox assertions, and mixed
object + data `HasKey` axioms. -/
def Problem.isSROIQD (p : Problem) (rank : Rank) : Bool :=
  p.root.isSROIQD &&
  p.tbox.all (fun q => q.sub.isSROIQD && q.sup.isSROIQD) &&
  p.rules.all (fun (r, s) => isCoreObjPropIRI r.1 && isCoreObjPropIRI s.1) &&
  p.chains.all (fun c => isCoreObjPropIRI c.head && c.bodyNames.all isCoreObjPropIRI) &&
  p.chars.reflexive.all isCoreObjPropIRI &&
  p.chars.irreflexive.all isCoreObjPropIRI &&
  p.chars.asymmetric.all isCoreObjPropIRI &&
  p.chars.disjoint.all (fun (r, s) => isCoreObjPropIRI r.1 && isCoreObjPropIRI s.1) &&
  p.classAssertions.all (fun (_, c) => c.isSROIQD) &&
  p.objAssertions.all (fun (r, _, _) => isCoreObjPropIRI r) &&
  p.negObjAssertions.all (fun (r, _, _) => isCoreObjPropIRI r) &&
  p.keys.all (fun k => k.cls.isSROIQD && k.objProps.all (fun r => isCoreObjPropIRI r.1) && k.dataProps.all isCoreDataPropIRI) &&
  p.subData.all (fun (r, s) => isCoreDataPropIRI r && isCoreDataPropIRI s) &&
  p.disjointData.all (fun (r, s) => isCoreDataPropIRI r && isCoreDataPropIRI s) &&
  p.funcData.all isCoreDataPropIRI &&
  p.dataRanges.all (fun (r, d) => isCoreDataPropIRI r && d.isSROIQD) &&
  p.dataAssertions.all (fun (r, _, l) => isCoreDataPropIRI r && (decodeLiteral l).isSome) &&
  p.negDataAssertions.all (fun (r, _, l) => isCoreDataPropIRI r && (decodeLiteral l).isSome) &&
  p.checkSimple && checkRegular rank p.rules p.chains

structure Problem.SROIQInput (rank : Rank) (p : Problem) : Prop where
  root : p.root.isSROIQ = true
  tbox : ∀ q ∈ p.tbox, q.sub.isSROIQ = true ∧ q.sup.isSROIQ = true
  rules : ∀ q ∈ p.rules, isCoreObjPropIRI q.1.1 = true ∧ isCoreObjPropIRI q.2.1 = true
  chains : ∀ c ∈ p.chains, isCoreObjPropIRI c.head = true ∧ ∀ r ∈ c.bodyNames, isCoreObjPropIRI r = true
  reflexive : ∀ r ∈ p.chars.reflexive, isCoreObjPropIRI r = true
  irreflexive : ∀ r ∈ p.chars.irreflexive, isCoreObjPropIRI r = true
  asymmetric : ∀ r ∈ p.chars.asymmetric, isCoreObjPropIRI r = true
  disjoint : ∀ q ∈ p.chars.disjoint, isCoreObjPropIRI q.1.1 = true ∧ isCoreObjPropIRI q.2.1 = true
  classAssertions : ∀ ac ∈ p.classAssertions, ac.2.isSROIQ = true
  objAssertions : ∀ rab ∈ p.objAssertions, isCoreObjPropIRI rab.1 = true
  negObjAssertions : ∀ rab ∈ p.negObjAssertions, isCoreObjPropIRI rab.1 = true
  keys : ∀ k ∈ p.keys, k.cls.isSROIQ = true ∧ (∀ r ∈ k.objProps, isCoreObjPropIRI r.1 = true) ∧ k.dataProps = []
  subData : p.subData = []
  disjointData : p.disjointData = []
  funcData : p.funcData = []
  dataRanges : p.dataRanges = []
  dataAssertions : p.dataAssertions = []
  negDataAssertions : p.negDataAssertions = []
  simple : p.checkSimple = true
  regular : checkRegular rank p.rules p.chains = true

structure Problem.SROIQDInput (rank : Rank) (p : Problem) : Prop where
  root : p.root.isSROIQD = true
  tbox : ∀ q ∈ p.tbox, q.sub.isSROIQD = true ∧ q.sup.isSROIQD = true
  rules : ∀ q ∈ p.rules, isCoreObjPropIRI q.1.1 = true ∧ isCoreObjPropIRI q.2.1 = true
  chains : ∀ c ∈ p.chains, isCoreObjPropIRI c.head = true ∧ ∀ r ∈ c.bodyNames, isCoreObjPropIRI r = true
  reflexive : ∀ r ∈ p.chars.reflexive, isCoreObjPropIRI r = true
  irreflexive : ∀ r ∈ p.chars.irreflexive, isCoreObjPropIRI r = true
  asymmetric : ∀ r ∈ p.chars.asymmetric, isCoreObjPropIRI r = true
  disjoint : ∀ q ∈ p.chars.disjoint, isCoreObjPropIRI q.1.1 = true ∧ isCoreObjPropIRI q.2.1 = true
  classAssertions : ∀ ac ∈ p.classAssertions, ac.2.isSROIQD = true
  objAssertions : ∀ rab ∈ p.objAssertions, isCoreObjPropIRI rab.1 = true
  negObjAssertions : ∀ rab ∈ p.negObjAssertions, isCoreObjPropIRI rab.1 = true
  keys : ∀ k ∈ p.keys, k.cls.isSROIQD = true ∧
    (∀ r ∈ k.objProps, isCoreObjPropIRI r.1 = true) ∧
    (∀ dp ∈ k.dataProps, isCoreDataPropIRI dp = true)
  subData : ∀ rs ∈ p.subData, isCoreDataPropIRI rs.1 = true ∧ isCoreDataPropIRI rs.2 = true
  disjointData : ∀ rs ∈ p.disjointData, isCoreDataPropIRI rs.1 = true ∧ isCoreDataPropIRI rs.2 = true
  funcData : ∀ dp ∈ p.funcData, isCoreDataPropIRI dp = true
  dataRanges : ∀ rd ∈ p.dataRanges, isCoreDataPropIRI rd.1 = true ∧ rd.2.isSROIQD = true
  dataAssertions : ∀ dal ∈ p.dataAssertions, isCoreDataPropIRI dal.1 = true ∧ (decodeLiteral dal.2.2).isSome = true
  negDataAssertions : ∀ dal ∈ p.negDataAssertions, isCoreDataPropIRI dal.1 = true ∧ (decodeLiteral dal.2.2).isSome = true
  simple : p.checkSimple = true
  regular : checkRegular rank p.rules p.chains = true

namespace Termination

open Sabrina.RoleChains.TransitivePaths (converse_converse)

/-! ### Finite `SROIQ` concept, guard, and role alphabets -/

/-- Seeds for `SROIQ(D)` include all base seeds, universal negated-nominal
constraints for negative object assertions and `HasKey` object properties
(enabling exact NFA guard reasoning even for composite/role-chain properties),
and data value concepts for positive and negative ABox data assertions. -/
def sroiqSeeds (p : Problem) : List Concept :=
  seeds p ++
    p.negObjAssertions.map (fun (r, _, b) => .all (r, false) (.nom b false)) ++
    (p.keys.flatMap (fun k => k.objProps.flatMap fun r =>
      p.nominals.map fun a => .all r (.nom (.named a) false)) ++
     p.dataAssertions.map (fun (r, _, l) => .dataValue r l true) ++
     p.negDataAssertions.map (fun (r, _, l) => .dataValue r l false))

def sroiqClos (p : Problem) : List Concept :=
  (.top :: .bottom :: (sroiqSeeds p).flatMap paired).eraseDups

private def sroiqClosIndexed (p : Problem) : List Concept :=
  eraseConceptDups (.top :: .bottom :: (sroiqSeeds p).flatMap paired)

@[csimp] private theorem sroiqClos_eq_indexed : sroiqClos = sroiqClosIndexed := rfl

def sroiqGuards (rank : Rank) (p : Problem) : List Guard :=
  ((sroiqClos p).flatMap fun
    | .all r c => guardStates rank p r c
    | _ => []).eraseDups

def sroiqConceptRoles : Concept → List IRI
  | .some r _ | .all r _ | .min _ r _ | .max _ r _ | .self r _ => [r.1]
  | _ => []

def sroiqRoleNames (p : Problem) : List IRI :=
  ((sroiqClos p).flatMap sroiqConceptRoles ++
    p.rules.flatMap (fun (r, s) => [r.1, s.1]) ++
    p.chains.flatMap (fun c => c.head :: c.bodyNames) ++
    p.chars.reflexive ++ p.chars.irreflexive ++ p.chars.asymmetric ++
    p.chars.disjoint.flatMap (fun (r, s) => [r.1, s.1]) ++
    p.objAssertions.map Prod.fst ++
    p.negObjAssertions.map Prod.fst ++
    p.keys.flatMap (fun k => k.objProps.map Prod.fst)).eraseDups

def sroiqConceptDataProps : Concept → List IRI
  | .dataSome dp _ | .dataAll dp _ | .dataValue dp _ _ | .dataMin _ dp _ | .dataMax _ dp _ => [dp]
  | _ => []

def sroiqDataProps (p : Problem) : List IRI :=
  ((sroiqClos p).flatMap sroiqConceptDataProps ++
    p.subData.flatMap (fun (r, s) => [r, s]) ++
    p.disjointData.flatMap (fun (r, s) => [r, s]) ++
    p.funcData ++
    p.dataRanges.map Prod.fst ++
    p.dataAssertions.map Prod.fst ++
    p.negDataAssertions.map Prod.fst ++
    p.keys.flatMap KeyAxiom.dataProps).eraseDups

def sroiqAlphabet (rank : Rank) (p : Problem) : List (Concept ⊕ Guard) :=
  (sroiqClos p).map Sum.inl ++ (sroiqGuards rank p).map Sum.inr

/-- Pairwise-blocking depth horizon for `SROIQ` (depends only on `sroiqClos`,
`sroiqGuards`, and `sroiqRoleNames`, never on the dynamic number of roots). -/
def sroiqMaxDepth (rank : Rank) (p : Problem) : Nat :=
  2 ^ (2 * (sroiqAlphabet rank p).length + 2 * (sroiqRoleNames p).length)

/-! ### Nominal-rooted blocked forest -/

/-- A finite forest of rooted trees in parent-before-child index order.
- Root nodes (`isRoot x = true`) represent the designated root `0`, named/anonymous
  ABox individuals (nominal level `0`), and NN-rule-generated nominal nodes
  (nominal level `≥ 1`). Root nodes are never blocked and may have arbitrary
  directed edges (`rootEdges`) between distinct roots.
- Blockable nodes (`isRoot x = false`) form rooted trees hanging off root nodes.
  Each blockable node stores its tree edge to `parent x` (`down`/`up`), its
  self-loops (`loops`), and any non-child edges to root nodes (`toRoot`). -/
structure BlockedForest where
  size : Nat
  isRoot : Fin (size + 1) → Bool
  root0 : isRoot 0 = true
  nomLevel : Fin (size + 1) → Nat
  parent : Fin (size + 1) → Fin (size + 1)
  parent_lt : ∀ x, isRoot x = false → (parent x).val < x.val
  labels : Fin (size + 1) → List Concept
  guardLabels : Fin (size + 1) → List Guard
  down : Fin (size + 1) → List IRI
  up : Fin (size + 1) → List IRI
  loops : Fin (size + 1) → List IRI
  rootEdges : List (IRI × Fin (size + 1) × Fin (size + 1))
  rootEdges_valid : ∀ e ∈ rootEdges, isRoot e.2.1 = true ∧ isRoot e.2.2 = true ∧ e.2.1 ≠ e.2.2
  toRoot : Fin (size + 1) → List (OrientedRole × Fin (size + 1))
  toRoot_valid : ∀ x e, e ∈ toRoot x → isRoot x = false ∧ isRoot e.2 = true ∧ parent x ≠ e.2
  noms : List (IRI × Fin (size + 1))
  noms_valid : ∀ q ∈ noms, isRoot q.2 = true
  anons : List ((String × String) × Fin (size + 1))
  anons_valid : ∀ q ∈ anons, isRoot q.2 = true
  unequal : List (Fin (size + 1) × Fin (size + 1))
  nnBounds : List (Fin (size + 1) × OrientedRole × Concept × List (Fin (size + 1)))
  nnBounds_valid : ∀ entry ∈ nnBounds,
    isRoot entry.1 = true ∧ ∀ o ∈ entry.2.2.2, isRoot o = true ∧ nomLevel o ≤ nomLevel entry.1 + 1
  blockedBy : Fin (size + 1) → Option (Fin (size + 1))
  keyDisjoint : List (Fin (size + 1) × Fin (size + 1) × IRI) := []
  keyDisjoint_valid : ∀ e ∈ keyDisjoint, isRoot e.1 = true ∧ isRoot e.2.1 = true := by
    intro _ h; cases h

namespace BlockedForest

abbrev Node (b : BlockedForest) := Fin (b.size + 1)

def Child (b : BlockedForest) (x y : b.Node) : Prop :=
  b.isRoot y = false ∧ b.parent y = x

inductive Anc (b : BlockedForest) : b.Node → b.Node → Prop where
  | parent {x y} : b.Child x y → Anc b x y
  | step {a x y} : Anc b a x → b.Child x y → Anc b a y

/-- Strict ancestors of `x` up to its tree root (empty for root nodes). -/
def ancestors (b : BlockedForest) (x : b.Node) : List b.Node :=
  if _h : b.isRoot x = true then [] else b.parent x :: b.ancestors (b.parent x)
termination_by x.val
decreasing_by exact b.parent_lt x (Bool.eq_false_iff.mpr ‹_›)

def depth (b : BlockedForest) (x : b.Node) : Nat := (b.ancestors x).length

/-! ### Blocking predicates -/

def DirectlyBlocked (b : BlockedForest) (x : b.Node) : Prop := (b.blockedBy x).isSome

def IndirectlyBlocked (b : BlockedForest) (x : b.Node) : Prop :=
  ∃ a, b.Anc a x ∧ b.DirectlyBlocked a

def Unblocked (b : BlockedForest) (x : b.Node) : Prop :=
  b.blockedBy x = none ∧ ¬ b.IndirectlyBlocked x

def target (b : BlockedForest) (x : b.Node) : b.Node := (b.blockedBy x).getD x

/-! ### Disjoint edge geometry -/

def Down (b : BlockedForest) (r : OrientedRole) (y : b.Node) : Prop :=
  r.1 ∈ if r.2 then b.up y else b.down y

def RootEdge (b : BlockedForest) (r : OrientedRole) (x y : b.Node) : Prop :=
  if r.2 then (r.1, y, x) ∈ b.rootEdges else (r.1, x, y) ∈ b.rootEdges

def Edge (b : BlockedForest) (r : OrientedRole) (x y : b.Node) : Prop :=
  (x = y ∧ r.1 ∈ b.loops x) ∨
  (b.isRoot x = true ∧ b.isRoot y = true ∧ b.RootEdge r x y) ∨
  (b.Child x y ∧ b.Down r y) ∨
  (b.Child y x ∧ b.Down (converse r) x) ∨
  (r, y) ∈ b.toRoot x ∨
  (converse r, x) ∈ b.toRoot y

/-! ### Pairwise blocking and validity -/

structure PairMatch (b : BlockedForest) (x y : b.Node) : Prop where
  parentLabels : ∀ c, c ∈ b.labels (b.parent x) ↔ c ∈ b.labels (b.parent y)
  labels : ∀ c, c ∈ b.labels x ↔ c ∈ b.labels y
  parentGuards : ∀ g, g ∈ b.guardLabels (b.parent x) ↔ g ∈ b.guardLabels (b.parent y)
  guards : ∀ g, g ∈ b.guardLabels x ↔ g ∈ b.guardLabels y
  roles : ∀ r, b.Down r x ↔ b.Down r y

/-- Anywhere pairwise blocking: a blocker is any earlier non-root node that is itself
    unblocked and matches the blocked node, its parent and the edge between them. Roots and
    children of roots are never blocked. Creation order keeps blocking well-founded. -/
structure BlockingValid (b : BlockedForest) : Prop where
  blocker : ∀ x y, b.blockedBy x = some y →
    (y.val < x.val ∧ b.isRoot x = false ∧ b.isRoot (b.parent x) = false) ∧
      b.isRoot y = false ∧ b.Unblocked y ∧ ¬ b.IndirectlyBlocked x ∧ b.PairMatch x y

/-! ### Individual lookup, semantics, and alphabet bounds -/

def indNode (b : BlockedForest) : Individual → Option b.Node
  | .named a => b.noms.lookup a
  | .anonymous doc lid => b.anons.lookup (doc, lid)

def isNamedRoot (b : BlockedForest) (x : b.Node) : Bool :=
  b.noms.any (fun q => q.2 == x)

def BoundTo (b : BlockedForest) (ind : Individual) (x : b.Node) : Prop :=
  match ind with
  | .named a => (a, x) ∈ b.noms
  | .anonymous doc lid => ((doc, lid), x) ∈ b.anons

theorem BoundTo.isRoot {b : BlockedForest} {ind : Individual} {x : b.Node}
    (h : b.BoundTo ind x) : b.isRoot x = true := by
  cases ind with
  | named a => exact b.noms_valid (a, x) h
  | anonymous doc lid => exact b.anons_valid ((doc, lid), x) h

structure BindingsValid (b : BlockedForest) (p : Problem) : Prop where
  nomComplete : ∀ a ∈ p.nominals, ∃ r, (a, r) ∈ b.noms
  anonComplete : ∀ k ∈ p.anons, ∃ r, (k, r) ∈ b.anons
  nomFunctional : ∀ a r₁ r₂, (a, r₁) ∈ b.noms → (a, r₂) ∈ b.noms → r₁ = r₂
  anonFunctional : ∀ k r₁ r₂, (k, r₁) ∈ b.anons → (k, r₂) ∈ b.anons → r₁ = r₂

structure Realizes (b : BlockedForest) (i : Interpretation datatypeMap)
    (env : b.Node → i.Object) : Prop where
  labels : ∀ x c, c ∈ b.labels x → holds i (env x) c
  edges : ∀ r x y, b.Edge r x y → holdsOriented i r (env x) (env y)
  guards : ∀ x g, g ∈ b.guardLabels x → g.Holds i (env x)
  unequal : ∀ x y, (x, y) ∈ b.unequal → env x ≠ env y
  noms : ∀ a x, (a, x) ∈ b.noms → env x = i.individuals (.named a)
  anons : ∀ k x, (k, x) ∈ b.anons → env x = i.individuals (.anonymous k.1 k.2)
  nnBounds : ∀ entry ∈ b.nnBounds, ∀ z : i.Object,
    holdsOriented i entry.2.1 (env entry.1) z → holds i z entry.2.2.1 →
      ∃ o ∈ entry.2.2.2, z = env o
  keyDisjoint : ∀ e ∈ b.keyDisjoint, ∀ y : i.Data,
    ¬ (i.dataProperties e.2.2 (env e.1) y ∧ i.dataProperties e.2.2 (env e.2.1) y)

def Sat (b : BlockedForest) (p : Problem) : Prop :=
  ∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ env, b.Realizes i env

def envNat (b : BlockedForest) {α : Type} (env : b.Node → α) (k : Nat) : α :=
  if h : k < b.size + 1 then env ⟨k, h⟩ else env 0

def rootSubjects (b : BlockedForest) : List (Nat × List Concept) :=
  ((List.finRange (b.size + 1)).filter b.isRoot).map fun r => (r.val, b.labels r)

def rootDataCSP (b : BlockedForest) (p : Problem) : DataCSP :=
  mkSubjectsDataCSP p b.rootSubjects (b.keyDisjoint.map fun (r₁, r₂, dp) => (r₁.val, r₂.val, dp))

def nodeDataCSP (b : BlockedForest) (p : Problem) (x : b.Node) : DataCSP :=
  mkSubjectsDataCSP p [(x.val, b.labels x)] []

def LabelsWithin (b : BlockedForest) (p : Problem) : Prop :=
  ∀ x, b.labels x ⊆ sroiqClos p

def GuardsWithin (b : BlockedForest) (rank : Rank) (p : Problem) : Prop :=
  ∀ x, b.guardLabels x ⊆ sroiqGuards rank p

def RolesWithin (b : BlockedForest) (p : Problem) : Prop :=
  (∀ x, b.down x ⊆ sroiqRoleNames p ∧ b.up x ⊆ sroiqRoleNames p ∧ b.loops x ⊆ sroiqRoleNames p) ∧
  (∀ e ∈ b.rootEdges, e.1 ∈ sroiqRoleNames p) ∧
  (∀ x e, e ∈ b.toRoot x → e.1.1 ∈ sroiqRoleNames p)

structure Within (b : BlockedForest) (rank : Rank) (p : Problem) : Prop where
  labels : b.LabelsWithin p
  guards : b.GuardsWithin rank p
  roles : b.RolesWithin p

/-! ### Clash-freedom and full `SROIQ(D)` saturation -/

structure BlockedClashFree (b : BlockedForest) (p : Problem) : Prop where
  bottom : ∀ x, .bottom ∉ b.labels x
  literal : ∀ x a, .lit a true ∈ b.labels x → .lit a false ∉ b.labels x
  unequal : ∀ x, (x, x) ∉ b.unequal
  nomNeg : ∀ x ind, .nom ind false ∈ b.labels x → ¬ b.BoundTo ind x
  irreflexive : ∀ r ∈ p.chars.irreflexive, ∀ x, ¬ b.Edge (r, false) x x
  asymmetric : ∀ r ∈ p.chars.asymmetric, ∀ x y, b.Edge (r, false) x y → ¬ b.Edge (r, false) y x
  disjoint : ∀ q ∈ p.chars.disjoint, ∀ x y, ¬ (b.Edge q.1 x y ∧ b.Edge q.2 x y)
  selfNeg : ∀ x r, .self r false ∈ b.labels x → ¬ b.Edge r x x
  rootData : (solveDataCSP (b.rootDataCSP p)).isSome = true
  nodeData : ∀ x, b.Unblocked x → b.isRoot x = false →
    (solveDataCSP (b.nodeDataCSP p x)).isSome = true

/-- Complete saturation for a blocked `SROIQ(D)` forest.
In addition to the `SRIQ` conditions:
- All ABox assertions (`classAssertions`, `objAssertions`, `negObjAssertions`,
  `sameInds`, `diffInds`, `dataAssertions`, `negDataAssertions`) are represented
  on the bound root nodes;
- Positive nominals are merged (`nomPos`);
- For root nodes, witnesses for `some`/`min` are unblocked, and non-child
  blockable qualified neighbors of a root upper bound are eliminated by the
  NN-rule (`nnEliminated`);
- For `HasKey`, named roots are split on `k.cls` and on key object-property
  edges vs universal negated-nominal guards, and matching named roots are either
  merged (`x = y`) or separated on a key data property (`(x, y, dp) ∈ b.keyDisjoint`). -/
structure BlockedSaturated (b : BlockedForest) (rank : Rank) (p : Problem) : Prop where
  blocking : b.BlockingValid
  bindings : b.BindingsValid p
  root : p.root ∈ b.labels 0
  classAssertions : ∀ ac ∈ p.classAssertions, ∀ r, b.BoundTo ac.1 r → ac.2 ∈ b.labels r
  objAssertions : ∀ rab ∈ p.objAssertions, ∀ r₁ r₂,
    b.BoundTo rab.2.1 r₁ → b.BoundTo rab.2.2 r₂ → b.Edge (rab.1, false) r₁ r₂
  negObjAssertions : ∀ rab ∈ p.negObjAssertions, ∀ r₁,
    b.BoundTo rab.2.1 r₁ → .all (rab.1, false) (.nom rab.2.2 false) ∈ b.labels r₁
  sameInds : ∀ ab ∈ p.sameInds, ∀ r₁ r₂, b.BoundTo ab.1 r₁ → b.BoundTo ab.2 r₂ → r₁ = r₂
  diffInds : ∀ ab ∈ p.diffInds, ∀ r₁, b.BoundTo ab.1 r₁ → .nom ab.2 false ∈ b.labels r₁
  dataAssertions : ∀ dal ∈ p.dataAssertions, ∀ r, b.BoundTo dal.2.1 r →
    .dataValue dal.1 dal.2.2 true ∈ b.labels r
  negDataAssertions : ∀ dal ∈ p.negDataAssertions, ∀ r, b.BoundTo dal.2.1 r →
    .dataValue dal.1 dal.2.2 false ∈ b.labels r
  nomPos : ∀ x, b.Unblocked x → ∀ ind r, .nom ind true ∈ b.labels x → b.BoundTo ind r → x = r
  conj : ∀ x, b.Unblocked x → ∀ a c, .conj a c ∈ b.labels x → a ∈ b.labels x ∧ c ∈ b.labels x
  disj : ∀ x, b.Unblocked x → ∀ a c, .disj a c ∈ b.labels x → a ∈ b.labels x ∨ c ∈ b.labels x
  some : ∀ x, b.Unblocked x → ∀ r c, .some r c ∈ b.labels x →
    ∃ y, (b.isRoot x = true → b.Unblocked y) ∧ b.Edge r x y ∧ c ∈ b.labels y
  min : ∀ x, b.Unblocked x → ∀ n r c, .min n r c ∈ b.labels x →
    AtLeast n (fun y => (b.isRoot x = true → b.Unblocked y) ∧ b.Edge r x y ∧ c ∈ b.labels y)
  maxQual : ∀ x, b.Unblocked x → ∀ n r c, .max n r c ∈ b.labels x → ∀ y, b.Edge r x y →
    c ∈ b.labels y ∨ c.dual ∈ b.labels y
  nnEliminated : ∀ x, b.isRoot x = true → ∀ n r c, .max n r c ∈ b.labels x →
    ∀ y, b.Unblocked y → b.isRoot y = false → b.parent y ≠ x →
      b.Edge r x y → c ∉ b.labels y
  maxBound : ∀ x, b.Unblocked x → ∀ n r c, .max n r c ∈ b.labels x →
    ¬ AtLeast (n + 1) (fun y =>
      (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge r x y ∧ c ∈ b.labels y)
  selfPos : ∀ x, b.Unblocked x → ∀ r, .self r true ∈ b.labels x → b.Edge r x x
  tbox : ∀ q ∈ p.tbox, ∀ x, b.Unblocked x → q.sub.dual ∈ b.labels x ∨ q.sup ∈ b.labels x ∨
    ∃ a ∈ q.sub.lazyTriggers, Concept.lit a true ∉ b.labels x
  rules : ∀ q ∈ p.rules, ∀ x y, b.Edge q.1 x y → b.Edge q.2 x y
  reflexive : ∀ r ∈ p.chars.reflexive, ∀ x, b.Edge (r, false) x x
  guardStart : ∀ x, b.Unblocked x → ∀ r c, .all r c ∈ b.labels x →
    (⟨roleLanguage rank p r, c⟩ : Guard) ∈ b.guardLabels x
  guardStep : ∀ x y r, b.Edge r x y → ∀ g ∈ b.guardLabels x, ∀ k ∈ g.advance r,
    k ∈ b.guardLabels y
  guardAccept : ∀ x, ∀ g ∈ b.guardLabels x, g.state.nullable = true → g.filler ∈ b.labels x
  keyCls : ∀ k ∈ p.keys, ∀ x, b.isNamedRoot x = true →
    k.cls ∈ b.labels x ∨ k.cls.dual ∈ b.labels x
  keyObjSplit : ∀ k ∈ p.keys, ∀ r ∈ k.objProps, ∀ x, b.isNamedRoot x = true →
    ∀ a z, (a, z) ∈ b.noms →
      b.Edge r x z ∨ .all r (.nom (.named a) false) ∈ b.labels x
  keyMerge : ∀ k ∈ p.keys, ∀ x y, b.isNamedRoot x = true → b.isNamedRoot y = true →
    k.cls ∈ b.labels x → k.cls ∈ b.labels y →
    (∀ r ∈ k.objProps, ∃ z, b.isNamedRoot z = true ∧ b.Edge r x z ∧ b.Edge r y z) →
    x = y ∨ ∃ dp ∈ k.dataProps, (x, y, dp) ∈ b.keyDisjoint

/-! ### Pairwise blocking recomputation and depth bound -/

def sameMembers {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all (ys.contains ·) && ys.all (xs.contains ·)

def comparePair (b : BlockedForest) (x y : b.Node) : Bool :=
  sameMembers (b.labels (b.parent x)) (b.labels (b.parent y)) &&
    sameMembers (b.labels x) (b.labels y) &&
    sameMembers (b.guardLabels (b.parent x)) (b.guardLabels (b.parent y)) &&
    sameMembers (b.guardLabels x) (b.guardLabels y) &&
    sameMembers (b.down x) (b.down y) && sameMembers (b.up x) (b.up y)

/-! Blockers are assigned in node order. A node gets none when it is a root, a child of a
    root, or has a directly blocked ancestor; otherwise it gets the first earlier non-root
    node that is unblocked under the assignment so far and matches it pairwise. A
    set-invariant Bloom key filters candidates before the full comparison. -/

-- `1 <<< k` with `k < 31` stays far from the 63-bit scalar limit; `2 ^ k` and wide shifts
-- allocate through GMP.
def bloomOf (cs : List Concept) : Nat :=
  cs.foldl (fun acc c => acc ||| 1 <<< (hashConcept c % 31).toNat) 0

/-- Key of a node for blocker candidates: Bloom codes of its labels and its parent's. -/
def nodeKey (b : BlockedForest) (x : b.Node) : Nat × Nat :=
  (bloomOf (b.labels x), bloomOf (b.labels (b.parent x)))

/-- An earlier node that can block `x` under the assignment `look`. -/
def eligible (b : BlockedForest) (look : b.Node → Option b.Node)
    (keys : b.Node → Nat × Nat) (x y : b.Node) : Bool :=
  decide (y.val < x.val) && keys x == keys y && !b.isRoot y && (look y).isNone &&
    (b.ancestors y).all (fun a => (look a).isNone) && b.comparePair x y

def blockerFor (b : BlockedForest) (look : b.Node → Option b.Node)
    (keys : b.Node → Nat × Nat) (x : b.Node) : Option b.Node :=
  if b.isRoot x || b.isRoot (b.parent x) then none
  else if (b.ancestors x).any (fun a => (look a).isSome) then none
  else (List.finRange (b.size + 1)).find? (b.eligible look keys x)

/-- Blockers of the first `k` nodes. -/
def assignUpTo (b : BlockedForest) (keys : b.Node → Nat × Nat) :
    Nat → Array (Option b.Node)
  | 0 => #[]
  | k + 1 =>
    let arr := assignUpTo b keys k
    if h : k < b.size + 1 then
      arr.push (b.blockerFor (fun a => (arr[a.val]?).join) keys ⟨k, h⟩)
    else arr

/-- The assignment for all nodes. -/
def blockers (b : BlockedForest) (keys : b.Node → Nat × Nat) (x : b.Node) :
    Option b.Node :=
  ((assignUpTo b keys (b.size + 1))[x.val]?).join

/-- Recompute anywhere pairwise blocking for the current labels. -/
def reblock (b : BlockedForest) : BlockedForest :=
  let keyTable := Vector.ofFn fun x : b.Node => b.nodeKey x
  -- The whole assignment is computed once per call and shared by every lookup.
  let table := assignUpTo b (fun x => keyTable[x.val]) (b.size + 1)
  { b with blockedBy := fun x => (table[x.val]?).join }

inductive ForestPairToken where
  | parent (label : Concept ⊕ Guard)
  | child (label : Concept ⊕ Guard)
  | down (role : IRI)
  | up (role : IRI)
  deriving DecidableEq

def forestPairAlphabet (rank : Rank) (p : Problem) : List ForestPairToken :=
  (sroiqAlphabet rank p).map .parent ++ (sroiqAlphabet rank p).map .child ++
    (sroiqRoleNames p).map .down ++ (sroiqRoleNames p).map .up

def observed (b : BlockedForest) (x : b.Node) : ForestPairToken → Bool
  | .parent (.inl c) => (b.labels (b.parent x)).contains c
  | .parent (.inr g) => (b.guardLabels (b.parent x)).contains g
  | .child (.inl c) => (b.labels x).contains c
  | .child (.inr g) => (b.guardLabels x).contains g
  | .down r => (b.down x).contains r
  | .up r => (b.up x).contains r

def signature (b : BlockedForest) (rank : Rank) (p : Problem) (x : b.Node) :
    List ForestPairToken :=
  (forestPairAlphabet rank p).filter (b.observed x)

def nonrootPath (b : BlockedForest) (x : b.Node) : List b.Node :=
  if _h : b.isRoot x = true then [] else x :: b.nonrootPath (b.parent x)
termination_by x.val
decreasing_by exact b.parent_lt x (Bool.eq_false_iff.mpr ‹_›)

end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
