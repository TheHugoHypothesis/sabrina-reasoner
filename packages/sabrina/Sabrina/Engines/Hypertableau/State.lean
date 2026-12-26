import Sabrina.Engines.Hypertableau.DLClause

/-! # E-HYP: Trail-Based Mutable Completion Graph with Dependency Sets

    Implements a backtrackable, flat `Nat`-indexed completion graph (`HState`) for HermiT-style
    hypertableau search:
    - Union-find equality merging with exact undo trail (no graph cloning on backtrack).
    - Compact `DepSet` (inline `UInt64` bitmask for choice points `< 64`, sorted overflow array
      for `≥ 64`) for O(1) dependency-directed backjumping.
    - Exact proof-step log (`HStep`) unwound automatically on backtrack so clashes reconstruct a
      kernel-checkable `IntRefute` certificate cleanly.
    - Anywhere blocking predicate (subset + pairwise) for open-graph termination.
-/

namespace Sabrina.OWL2.Hypertableau

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Coupled

/-! ### 1. Compact Dependency Set (`DepSet`) -/

/-- Dependency set of choice-point IDs (`0, 1, 2, …`).
    Choice points `< 64` live inline in `bits` for zero-allocation union and lookup. -/
structure DepSet where
  bits : UInt64 := 0
  extra : Array Nat := #[]
  deriving Inhabited

namespace DepSet

@[inline] def empty : DepSet := {}

@[inline] def isEmpty (d : DepSet) : Bool :=
  d.bits == 0 && d.extra.isEmpty

def singleton (c : Nat) : DepSet :=
  if c < 64 then { bits := (1 : UInt64) <<< c.toUInt64 }
  else { extra := #[c] }

def union (a b : DepSet) : DepSet :=
  let bits := a.bits ||| b.bits
  if a.extra.isEmpty then { bits, extra := b.extra }
  else if b.extra.isEmpty then { bits, extra := a.extra }
  else Id.run do
    let mut out : Array Nat := Array.mkEmpty (a.extra.size + b.extra.size)
    let mut i := 0
    let mut j := 0
    while i < a.extra.size && j < b.extra.size do
      let x := a.extra[i]!
      let y := b.extra[j]!
      if x < y then
        out := out.push x; i := i + 1
      else if y < x then
        out := out.push y; j := j + 1
      else
        out := out.push x; i := i + 1; j := j + 1
    while i < a.extra.size do
      out := out.push a.extra[i]!; i := i + 1
    while j < b.extra.size do
      out := out.push b.extra[j]!; j := j + 1
    return { bits, extra := out }

def contains (d : DepSet) (c : Nat) : Bool :=
  if c < 64 then
    (d.bits &&& ((1 : UInt64) <<< c.toUInt64)) != 0
  else
    d.extra.contains c

def remove (d : DepSet) (c : Nat) : DepSet :=
  if c < 64 then
    { d with bits := d.bits &&& (~~~((1 : UInt64) <<< c.toUInt64)) }
  else if d.extra.isEmpty then d
  else
    { d with extra := d.extra.filter (· != c) }

/-- True iff every choice-point ID in `a` is also in `b`. -/
@[inline] def isSubsetOf (a b : DepSet) : Bool :=
  (a.bits &&& (~~~b.bits)) == 0 &&
  (a.extra.isEmpty || a.extra.all fun c => b.extra.contains c)

end DepSet

/-! ### 2. Proof Step Log (`HStep`) -/

/-- Linear proof step logged during hypertableau propagation, matching `IntRefute` 1-to-1. -/
inductive HStep where
  | satTransfer (u j : Nat) (ks : Array Nat)
  | addTop (u j : Nat)
  | told (u idx : Nat)
  | conjElim (u j : Nat)
  | conjIntro (u l r k : Nat)
  | disjIntro (u j k : Nat) (isRight : Bool)
  | existIntro (u w ρ f k : Nat)
  | selfIntro (u ρ k : Nat)
  | selfElim (u j ρ : Nat)
  | reflexiveEdge (u idx : Nat)
  | roleSub (u w ρ s : Nat)
  | roleInv (u w ρ : Nat)
  | roleChain (nodes : Array Nat) (roles : Array Nat) (chainIdx : Nat)
  /-- Its new nodes are the `cnt` from `wStart` on. -/
  | existsElim (u j wStart cnt : Nat)
  | allElim (u w j ρ : Nat)
  | nomMerge (u w j : Nat)
  /-- Its new node is `w`. -/
  | introNom (w : Nat) (a : Individual) (j : Nat)
  | aboxClass (u idx : Nat)
  | aboxObj (u w idx : Nat)
  | aboxSame (u idx : Nat)
  | aboxData (u idx : Nat) (isNeg : Bool)
  | dataImpliesStep (u j k : Nat)
  deriving Inhabited

/-- Wrap a single `HStep` around an `IntRefute`. -/
def wrapOneHStep (step : HStep) (acc : IntRefute) : IntRefute :=
  match step with
  | .satTransfer u j ks => .satTransfer u j ks acc
  | .addTop u j => .addTop u j acc
  | .told u idx => .told u idx acc
  | .conjElim u j => .conjElim u j acc
  | .conjIntro u l r k => .conjIntro u l r k acc
  | .disjIntro u j k isR => .disjIntro u j k isR acc
  | .existIntro u w ρ f k => .existIntro u w ρ f k acc
  | .selfIntro u ρ k => .selfIntro u ρ k acc
  | .selfElim u j ρ => .selfElim u j ρ acc
  | .reflexiveEdge u idx => .reflexiveEdge u idx acc
  | .roleSub u w ρ s => .roleSub u w ρ s acc
  | .roleInv u w ρ => .roleInv u w ρ acc
  | .roleChain ns rs ci => .roleChain ns rs ci acc
  | .existsElim u j _ _ => .existsElim u j acc
  | .allElim u w j ρ => .allElim u w j ρ acc
  | .nomMerge u w j => .nomMerge u w j acc
  | .introNom _ a j => .introNom a j acc
  | .aboxClass u idx => .aboxClass u idx acc
  | .aboxObj u w idx => .aboxObj u w idx acc
  | .aboxSame u idx => .aboxSame u idx acc
  | .aboxData u idx isNeg => .aboxData u idx isNeg acc
  | .dataImpliesStep u j k => .dataImpliesStep u j k acc

/-- The refutation that the search builds. It names nodes as the search does, so a part of it stands
whatever other nodes the search made before. An `IntRefute` instead numbers each new node with the next free
number; `HProof.toIntRefute` gives those numbers once the proof is complete. -/
inductive HProof where
  /-- A clash, as the `IntRefute` leaf for it. -/
  | clash (leaf : IntRefute)
  | steps (ss : Array HStep) (next : HProof)
  | disjElim (u j : Nat) (left right : HProof)
  | choose (u j negJ : Nat) (pos neg : HProof)
  | maxMerge (u j : Nat) (ws roles : Array Nat) (branches : List (Nat × Nat × HProof))
  deriving Inhabited

/-- Apply `ν` to the nodes of a step. -/
def HStep.rename (ν : Nat → Nat) : HStep → HStep
  | .satTransfer u j ks => .satTransfer (ν u) j ks
  | .addTop u j => .addTop (ν u) j
  | .told u idx => .told (ν u) idx
  | .conjElim u j => .conjElim (ν u) j
  | .conjIntro u l r k => .conjIntro (ν u) l r k
  | .disjIntro u j k isR => .disjIntro (ν u) j k isR
  | .existIntro u w ρ f k => .existIntro (ν u) (ν w) ρ f k
  | .selfIntro u ρ k => .selfIntro (ν u) ρ k
  | .selfElim u j ρ => .selfElim (ν u) j ρ
  | .reflexiveEdge u idx => .reflexiveEdge (ν u) idx
  | .roleSub u w ρ s => .roleSub (ν u) (ν w) ρ s
  | .roleInv u w ρ => .roleInv (ν u) (ν w) ρ
  | .roleChain ns rs ci => .roleChain (ns.map ν) rs ci
  | .existsElim u j wStart cnt => .existsElim (ν u) j wStart cnt
  | .allElim u w j ρ => .allElim (ν u) (ν w) j ρ
  | .nomMerge u w j => .nomMerge (ν u) (ν w) j
  | .introNom w a j => .introNom w a j
  | .aboxClass u idx => .aboxClass (ν u) idx
  | .aboxObj u w idx => .aboxObj (ν u) (ν w) idx
  | .aboxSame u idx => .aboxSame (ν u) idx
  | .aboxData u idx isNeg => .aboxData (ν u) idx isNeg
  | .dataImpliesStep u j k => .dataImpliesStep (ν u) j k

/-- Apply `ν` to the nodes of a clash. -/
def renameClash (ν : Nat → Nat) : IntRefute → IntRefute
  | .clashBot u j => .clashBot (ν u) j
  | .clashDual u j k => .clashDual (ν u) j k
  | .clashSat u j => .clashSat (ν u) j
  | .clashNeqSelf u => .clashNeqSelf (ν u)
  | .clashIrref u idx => .clashIrref (ν u) idx
  | .clashAsym u w idx => .clashAsym (ν u) (ν w) idx
  | .clashDisj u w idx => .clashDisj (ν u) (ν w) idx
  | .clashSelfNeg u j ρ => .clashSelfNeg (ν u) j ρ
  | .clashDiffInd u idx => .clashDiffInd (ν u) idx
  | .clashNegObj u w idx => .clashNegObj (ν u) (ν w) idx
  | .clashData u js => .clashData (ν u) js
  | other => other

private local instance : Inhabited IntRefute := ⟨.clashBot 0 0⟩

/-- Number the nodes as the checker does. `num` has the numbers of the nodes made so far, and `next` is the
next free one. -/
partial def HProof.toIntRefute (num : Std.TreeMap Nat Nat) (next : Nat) : HProof → IntRefute
  | .clash leaf => renameClash ν leaf
  | .steps ss pf =>
    let (num', next', ss') := ss.foldl (init := (num, next, #[])) fun (num, next, out) step =>
      let out := out.push (step.rename (num.getD · 0))
      match step with
      | .existsElim _ _ wStart cnt =>
        ((List.range cnt).foldl (init := num) fun m i => m.insert (wStart + i) (next + i), next + cnt, out)
      | .introNom w _ _ => (num.insert w next, next + 1, out)
      | _ => (num, next, out)
    ss'.foldr wrapOneHStep (pf.toIntRefute num' next')
  | .disjElim u j l r => .disjElim (ν u) j (l.toIntRefute num next) (r.toIntRefute num next)
  | .choose u j nj l r => .choose (ν u) j nj (l.toIntRefute num next) (r.toIntRefute num next)
  | .maxMerge u j ws roles bs =>
    .maxMerge (ν u) j (ws.map ν) roles (bs.map fun (a, b, pf) => (ν a, ν b, pf.toIntRefute num next))
where
  ν (u : Nat) : Nat := num.getD u 0

/-- Whether the proof has at most about `n` steps. -/
def HProof.isSmall : Nat → HProof → Bool
  | 0, _ => false
  | _, .clash _ => true
  | n + 1, .steps ss next => ss.size ≤ n && next.isSmall (n - ss.size)
  | n + 1, .disjElim _ _ l r | n + 1, .choose _ _ _ l r => l.isSmall (n / 2) && r.isSmall (n / 2)
  | n + 1, .maxMerge _ _ _ _ bs => bs.all fun b => b.2.2.isSmall (n / 2)

/-- Put before `pf` those of `steps` that depend on no other choices than `deps`, which are the choices the
clash of `pf` depends on. The dependencies of a step include those of its premises and of its nodes, so what
`pf` needs is kept. -/
def HProof.after (steps : Array (HStep × DepSet)) (deps : DepSet) (pf : HProof) : HProof :=
  let kept := steps.filterMap fun (step, dep) => if dep.isSubsetOf deps then some step else none
  if kept.isEmpty then pf else .steps kept pf

/-! ### 3. Flat Completion-Graph State (`HState`) -/

/-- The automaton of the role chains, with the roles that chains affect. A universal `∀ρ.g` over such a role
travels along paths: the state `(ρ, g, q)` at a node says that every path from it that the automaton accepts
from `q` leads to `g`. States are numbers here. -/
structure ChainAuto where
  auto : RoleAuto
  affSet : Std.HashSet Nat
  numConcepts : Nat

namespace ChainAuto

def of? (cb : ClauseBase) (ctxSat : LocalCertCtx) : Option ChainAuto :=
  ctxSat.auto?.map ({ auto := ·, affSet := ctxSat.affSet, numConcepts := cb.numConcepts })

/-- The state in which the universal `∀ρ.g` starts, if chains affect `ρ`. -/
@[inline] def start (a : ChainAuto) (ρ g : Nat) : Option Nat :=
  if a.affSet.contains ρ then some ((ρ * a.numConcepts + g) * a.auto.numStates + a.auto.init.getD ρ 0) else none

/-- The state after an edge with role `r`, if a path goes on there. -/
@[inline] def next (a : ChainAuto) (x r : Nat) : Option Nat :=
  let q := x % a.auto.numStates
  (a.auto.step.getD q {})[r]?.map (x - q + ·)

/-- The parts `((ρ, g), q)` of a state. -/
@[inline] def parts (a : ChainAuto) (x : Nat) : (Nat × Nat) × Nat :=
  let pair := x / a.auto.numStates
  ((pair / a.numConcepts, pair % a.numConcepts), x % a.auto.numStates)

end ChainAuto

/-- Precomputed per-blocker obligation summary so `computeBlocking` never rescans
    `b`'s full `labelList × outEdges` for every candidate node `u`. -/
structure BlockerInfo where
  node : Nat
  lset : Std.HashSet Nat
  lsize : Nat
  alls : Array (Nat × Nat)           -- `(ρ', g')` from `allInfo` on `b`
  tightMaxs : Array (Nat × Nat)      -- `(sRole, d)` from `maxInfo` on `b` where `b` is actually tight (or `cnt == 0`)
  allMaxRoles : Array Nat            -- all `sRole` from `maxInfo` on `b` (for self-loop guard only)
  minGe2 : Array Nat                 -- `ρ` from `minInfo` with `cnt ≥ 2` on `b`
  negSelfs : Array Nat               -- `r` from `negSelfInfo` on `b`
  predExs : Array (Nat × Nat)        -- `(ρ, f)` existentials on `b` lacking a forward witness
  chainStates : Array Nat            -- `HState.chainAt` on `b`
  deriving Inhabited

/-- How far the blocking of a graph is known, in ascending node order. -/
structure BlockScan where
  /-- Blocked node ↦ the node that blocks it. -/
  blockerOf : Std.HashMap Nat Nat := {}
  /-- The unblocked nodes, in ascending order. -/
  unblocked : Array BlockerInfo := #[]
  deriving Inhabited

/-- The part of `scan` about the nodes before `u`. -/
def BlockScan.before (scan : BlockScan) (u : Nat) : BlockScan := Id.run do
  let mut unblocked := scan.unblocked
  while !unblocked.isEmpty && unblocked.back!.node ≥ u do
    unblocked := unblocked.pop
  return { blockerOf := scan.blockerOf.filter fun v _ => v < u, unblocked }

/-- Flat `Nat`-indexed completion graph for `E-HYP`. What grows with the graph is kept by node, in arrays: a
choice point keeps the state, so the first change of a branch copies the array and the entries of the nodes it
touches, while one table for the whole graph would be copied in full. -/
structure HState where
  rep : Array Nat := #[0]
  parent : Array (Option (Nat × Nat)) := #[none]     -- u ↦ some (parent, incomingRole)
  depth : Array Nat := #[0]
  /-- The choices that the existence of a node depends on. -/
  nodeDeps : Array DepSet := #[DepSet.empty]
  isRoot : Array Bool := #[true]
  isNomNode : Array Bool := #[false]
  labels : Array (Std.HashSet Nat) := #[{}]
  labelList : Array (Array Nat) := #[#[]]
  labelDeps : Array (Std.HashMap Nat DepSet) := #[{}]   -- u ↦ label ↦ deps
  outEdges : Array (Array (Nat × Nat)) := #[#[]]       -- u ↦ #[(ρ, w)]
  inEdges : Array (Array (Nat × Nat)) := #[#[]]        -- w ↦ #[(ρ, u)]
  edgeDeps : Array (Std.HashMap (Nat × Nat) DepSet) := #[{}] -- u ↦ (ρ, w) ↦ deps
  negs : Std.HashSet (Nat × Nat) := {}
  negDeps : Std.HashMap (Nat × Nat) DepSet := {}
  nomCanonical : Std.HashMap Nat Nat := {}             -- nomConceptId ↦ canonical node u
  expanded : Array (Std.HashSet Nat) := #[{}]          -- u ↦ exist/min/disj/all ids already fired
  delegated : Std.HashMap (Nat × Nat) (Nat × Nat × Nat × Nat × Nat) := {} -- (u, existId) ↦ (ρ, f, satNodeV, uLabSz, uOutSz)
  /-- The states of the chain universals that reach a node (`ChainAuto`). They are for blocking and
  delegation only: propagation adds the edges of a chain itself. -/
  chainAt : Array (Std.HashSet Nat) := #[{}]
  /-- The blocking of the nodes before `scanFrom`, the first node changed since the last scan. -/
  scan : BlockScan := {}
  scanFrom : Nat := 0
  transferred : Array (Std.HashSet Nat) := #[{}]       -- u ↦ satNodes already transferred
  clauseFired : Array (Std.HashSet Nat) := #[{}]       -- u ↦ clauseIds already fired
  labelQ : Array (Nat × Nat) := #[]
  labelQHead : Nat := 0
  edgeQ : Array (Nat × Nat × Nat) := #[]
  edgeQHead : Nat := 0
  /-- Nodes with new data labels, whose data ranges are to be solved when propagation is done. -/
  dataDirty : Std.HashSet Nat := {}
  /-- The data antecedents that the last solution of a node leaves to be decided. -/
  dataOpen : Std.HashMap Nat (Array Nat) := {}
  steps : Array (HStep × DepSet) := #[]
  /-- The labels, edges and chain matches that the last propagation went through. -/
  work : Nat := 0
  nextChoice : Nat := 0
  deriving Inhabited

namespace HState

def numNodes (s : HState) : Nat := s.rep.size

/-- Find union-find representative (non-mutating so undo stays exact). -/
partial def find (s : HState) (u : Nat) : Nat :=
  let r := s.rep.getD u u
  if r == u then u else s.find r

@[inline] def hasLabel (s : HState) (u k : Nat) : Bool :=
  (s.labels.getD u {}).contains k

@[inline] def labelDep (s : HState) (u k : Nat) : DepSet :=
  (s.labelDeps.getD u {}).getD k DepSet.empty

@[inline] def nodeDep (s : HState) (u : Nat) : DepSet :=
  s.nodeDeps.getD u DepSet.empty

@[inline] def edgeDep (s : HState) (ρ u w : Nat) : DepSet :=
  (s.edgeDeps.getD u {}).getD (ρ, w) DepSet.empty

@[inline] def hasEdge (s : HState) (ρ u w : Nat) : Bool :=
  (s.edgeDeps.getD u {}).contains (ρ, w)

@[inline] def isUnequal (s : HState) (u w : Nat) : Bool :=
  let ru := s.find u
  let rw := s.find w
  s.negs.contains (ru, rw) || s.negs.contains (rw, ru)

@[inline] def negDep (s : HState) (u w : Nat) : DepSet :=
  let ru := s.find u
  let rw := s.find w
  match s.negDeps[(ru, rw)]? with
  | some d => d
  | none => s.negDeps.getD (rw, ru) DepSet.empty

@[inline] def isActive (s : HState) (u : Nat) : Bool :=
  u < s.rep.size && s.rep.getD u u == u

def pushStep (s : HState) (step : HStep) (dep : DepSet := DepSet.empty) : HState :=
  { s with steps := s.steps.push (step, dep) }

def addFreshNode (s : HState) (par : Nat) (inRole : Nat) (dep : DepSet) (root : Bool := false) : HState × Nat :=
  let u := s.rep.size
  let d := if root then 0 else s.depth.getD par 0 + 1
  ({ s with
      rep := s.rep.push u
      parent := s.parent.push (if root then none else some (par, inRole))
      depth := s.depth.push d
      nodeDeps := s.nodeDeps.push dep
      isRoot := s.isRoot.push root
      isNomNode := s.isNomNode.push false
      labels := s.labels.push {}
      labelList := s.labelList.push #[]
      labelDeps := s.labelDeps.push {}
      edgeDeps := s.edgeDeps.push {}
      expanded := s.expanded.push {}
      transferred := s.transferred.push {}
      clauseFired := s.clauseFired.push {}
      chainAt := s.chainAt.push {}
      outEdges := s.outEdges.push #[]
      inEdges := s.inEdges.push #[] }, u)

def addLabel (s : HState) (u k : Nat) (dep : DepSet) : HState × Bool :=
  let u := s.find u
  if u ≥ s.rep.size then (s, false)
  else if (s.labels[u]!).contains k then (s, false)
  else
    ({ s with
        labels := s.labels.modify u (·.insert k)
        labelList := s.labelList.modify u (·.push k)
        labelDeps := s.labelDeps.modify u (·.insert k dep)
        scanFrom := min s.scanFrom (match s.parent.getD u none with | some (up, _) => min u up | none => u)
        labelQ := s.labelQ.push (u, k) }, true)

/-- Let chain universals `(node, state)` travel along the edges of the graph, as far as they are new. -/
def spreadChains (s0 : HState) (chains : ChainAuto) (start : Array (Nat × Nat)) : HState := Id.run do
  let mut s := s0
  let mut work := start
  while !work.isEmpty do
    let (u0, x) := work.back!
    work := work.pop
    let u := s.find u0
    if (s.chainAt.getD u {}).contains x then continue
    s := { s with
      chainAt := s.chainAt.modify u (·.insert x)
      scanFrom := min s.scanFrom (match s.parent.getD u none with | some (up, _) => min u up | none => u) }
    for (r, w) in s.outEdges.getD u #[] do
      if let some y := chains.next x r then
        work := work.push (w, y)
  return s

def addEdge (s : HState) (ρ u w : Nat) (dep : DepSet) : HState × Bool :=
  let u := s.find u
  let w := s.find w
  if u ≥ s.rep.size || w ≥ s.rep.size then (s, false)
  else if s.hasEdge ρ u w then (s, false)
  else
    ({ s with
        outEdges := s.outEdges.modify u (·.push (ρ, w))
        inEdges := s.inEdges.modify w (·.push (ρ, u))
        edgeDeps := s.edgeDeps.modify u (·.insert (ρ, w) dep)
        scanFrom := min s.scanFrom (min u w)
        edgeQ := s.edgeQ.push (ρ, u, w) }, true)

def addNeg (s : HState) (u w : Nat) (dep : DepSet := DepSet.empty) : HState :=
  let u := s.find u
  let w := s.find w
  if s.negs.contains (u, w) || s.negs.contains (w, u) then s
  else { s with negs := s.negs.insert (u, w), negDeps := s.negDeps.insert (u, w) dep }

def setNomCanonical (s : HState) (j u : Nat) : HState :=
  { s with
    nomCanonical := s.nomCanonical.insert j u
    isNomNode := if u < s.isNomNode.size then s.isNomNode.set! u true else s.isNomNode }

def markExpanded (s : HState) (u j : Nat) : HState × Bool :=
  if (s.expanded.getD u {}).contains j then (s, false)
  else ({ s with expanded := s.expanded.modify u (·.insert j) }, true)

/-- Counts what a delegation from `u` depends on besides its labels. It only grows. -/
@[inline] def linksAt (s : HState) (u : Nat) : Nat :=
  (s.outEdges.getD u #[]).size + (s.chainAt.getD u {}).size

def setDelegated (s : HState) (u j ρ f v : Nat) : HState :=
  { s with delegated := s.delegated.insert (u, j) (ρ, f, v, (s.labelList.getD u #[]).size, s.linksAt u) }

def clearDelegated (s : HState) (u j : Nat) : HState :=
  { s with delegated := s.delegated.erase (u, j) }

def markTransferred (s : HState) (u j : Nat) : HState × Bool :=
  if (s.transferred.getD u {}).contains j then (s, false)
  else ({ s with transferred := s.transferred.modify u (·.insert j) }, true)

def markClauseFired (s : HState) (u clId : Nat) : HState × Bool :=
  if (s.clauseFired.getD u {}).contains clId then (s, false)
  else ({ s with clauseFired := s.clauseFired.modify u (·.insert clId) }, true)

/-- Merge `drop` into `keep` (exact match for `RBranch.mergeNodes keep drop`), copying labels
    and incident edges into `keep` with merged dependency sets. -/
def mergeInto (s : HState) (keep drop : Nat) (dep : DepSet) : HState := Id.run do
  let keep := s.find keep
  let drop := s.find drop
  if keep == drop then return s
  let mut st := { s with rep := s.rep.set! drop keep, scanFrom := min s.scanFrom (min drop keep) }
  -- Copy labels from `drop` to `keep`.
  for k in st.labelList.getD drop #[] do
    let d := DepSet.union dep (st.labelDep drop k)
    let (st', _) := st.addLabel keep k d
    st := st'
  -- Copy outgoing edges from `drop` to `keep`.
  for (ρ, w) in st.outEdges.getD drop #[] do
    let rw := st.find w
    let d := DepSet.union dep (st.edgeDep ρ drop w)
    let (st', _) := st.addEdge ρ keep rw d
    st := st'
  -- Copy incoming edges into `drop` to `keep`.
  for (ρ, u) in st.inEdges.getD drop #[] do
    let ru := st.find u
    let d := DepSet.union dep (st.edgeDep ρ u drop)
    let (st', _) := st.addEdge ρ ru keep d
    st := st'
  -- Remap inequalities involving `drop` to `keep` (matching `RBranch.mergeNodes`).
  if !st.negs.isEmpty then
    let mut newNegs : Std.HashSet (Nat × Nat) := {}
    let mut newNegDeps : Std.HashMap (Nat × Nat) DepSet := {}
    for (a, b) in st.negs do
      let a' := if a == drop then keep else a
      let b' := if b == drop then keep else b
      let d0 := st.negDeps.getD (a, b) DepSet.empty
      let d := if a == drop || b == drop then DepSet.union dep d0 else d0
      if !newNegs.contains (a', b') then
        newNegs := newNegs.insert (a', b')
        newNegDeps := newNegDeps.insert (a', b') d
    st := { st with negs := newNegs, negDeps := newNegDeps }
  return st

/-- Merge `a` and `b`, preferring roots, nominal nodes, or lower IDs. Returns `(state, keep, drop)`. -/
def mergeNodes (s : HState) (a b : Nat) (dep : DepSet) : HState × Nat × Nat :=
  let ra := s.find a
  let rb := s.find b
  if ra == rb then (s, ra, rb)
  else
    let keepFirst :=
      if s.isRoot.getD ra false != s.isRoot.getD rb false then s.isRoot.getD ra false
      else if s.isNomNode.getD ra false != s.isNomNode.getD rb false then s.isNomNode.getD ra false
      else ra ≤ rb
    let keep := if keepFirst then ra else rb
    let drop := if keepFirst then rb else ra
    (s.mergeInto keep drop dep, keep, drop)

/-! ### 4. Anywhere Blocking -/

/-- Whether an edge between `u` and `w` can only come from role chains: apart from the edges of individuals, the
others join a node and its parent. With the automaton of the chains, the checker finds such edges itself, so a model
goes without them. Else no node below a transitive role could stand for another: all its ancestors are neighbours. -/
def isImplied (s : HState) (chains? : Option ChainAuto) (u w : Nat) : Bool :=
  let isParent := fun (v child : Nat) => match s.parent.getD child none with
    | some (p, _) => s.find p == v
    | none => false
  chains?.isSome && u != w && !s.isNomNode.getD u false && !s.isNomNode.getD w false && !isParent u w && !isParent w u

/-- Decide whether `u` is blocked, given the blocking of the nodes before it: HermiT-style
    directly-unblocked core/anywhere blocking.
    - Subset condition `L(u) ⊆ L(b)` against an earlier directly-unblocked non-nominal node `b < u`.
    - The chain universals that reach `u` reach `b`, and those that `b` sends back have reached the parent.
    - Forward `existTriggersByRole` safety on incoming edges.
    - Inverse `all`, tight-only `maxTightParent`, and `PredSome` safety when `hasInverses`. -/
def scanBlocking (s : HState) (cb : ClauseBase) (chains? : Option ChainAuto) (hasInverses : Bool)
    (scan : BlockScan) (u : Nat) : BlockScan := Id.run do
  let mkBlockerInfo := fun (b : Nat) (blk : Std.HashMap Nat Nat) =>
    let bSet := s.labels.getD b {}
    let bList := s.labelList.getD b #[]
    let bOuts := s.outEdges.getD b #[]
    let bPar? := s.parent.getD b none
    Id.run do
      -- Precompute all non-back outgoing edges of `b` (roles & targets) so `tightMaxs` only
      -- tracks `(sRole, d)` constraints where `b` actually has ≥ `cnt` qualifying forward edges!
      -- Non-tight functional constraints (`0` outgoing edges) never trigger `maxTightParent`.
      let mut fwdRoleTargets : Std.HashMap Nat (Array Nat) := {}
      for (er, w0) in bOuts do
        let rw0 := s.find w0
        let rw := blk.getD rw0 rw0
        -- An individual comes before `b` but is no predecessor: whoever `b` stands for shares it.
        let isBack := (rw < b && !s.isNomNode.getD rw false) || match bPar? with
          | some (bp, bRole) =>
            s.find bp == rw && (cb.superRoles.getD (cb.inverseRole.getD bRole bRole) #[]).contains er
          | none => false
        if !isBack && !s.isImplied chains? b rw0 then
          for supR in cb.superRoles.getD er #[] do
            fwdRoleTargets := fwdRoleTargets.alter supR fun o =>
              let cur := o.getD #[]
              some (if cur.contains rw then cur else cur.push rw)
      let mut alls : Array (Nat × Nat) := #[]
      let mut tightMaxs : Array (Nat × Nat) := #[]
      let mut allMaxRoles : Array Nat := #[]
      let mut minGe2 : Array Nat := #[]
      let mut negSelfs : Array Nat := #[]
      let mut predExs : Array (Nat × Nat) := #[]
      for k in bList do
        if let some rg := cb.allInfo.getD k none then
          alls := alls.push rg
        else if let some (cnt, sRole, d) := cb.maxInfo.getD k none then
          allMaxRoles := allMaxRoles.push sRole
          if hasInverses then
            let isTight :=
              if cnt == 0 then true
              else
                let tgts := fwdRoleTargets.getD sRole #[]
                if tgts.size < cnt then false
                else
                  let qCnt := tgts.foldl (init := 0) fun acc rw =>
                    let wLab := s.labels.getD rw {}
                    let qual := wLab.contains d || match cb.dualOf.getD d none with
                      | some nd => !wLab.contains nd
                      | none => true
                    if qual then acc + 1 else acc
                  qCnt ≥ cnt
            if isTight then
              tightMaxs := tightMaxs.push (sRole, d)
        else if let some r := cb.negSelfInfo.getD k none then
          negSelfs := negSelfs.push r
        else
          if let some (cnt, ρ, _) := cb.minInfo.getD k none then
            if cnt ≥ 2 then minGe2 := minGe2.push ρ
          if hasInverses then
            let exCheck? : Option (Nat × Nat) :=
              match cb.someInfo.getD k none with
              | some rf => some rf
              | none =>
                match cb.minInfo.getD k none with
                | some (1, ρ, f) => some (ρ, f)
                | _ => none
            if let some (ρ, f) := exCheck? then
              let hasFwdWit := (fwdRoleTargets.getD ρ #[]).any fun rw => s.hasLabel rw f
              if !hasFwdWit then
                predExs := predExs.push (ρ, f)
      return ({ node := b, lset := bSet, lsize := bSet.size, alls, tightMaxs, allMaxRoles, minGe2, negSelfs, predExs, chainStates := (s.chainAt.getD b {}).toArray } : BlockerInfo)
  let { blockerOf, unblocked } := scan
  if s.isNomNode.getD u false then return scan
  if s.isRoot.getD u false then
    return { blockerOf, unblocked := unblocked.push (mkBlockerInfo u blockerOf) }
  let uLabels := s.labelList.getD u #[]
  let uSz := uLabels.size
  let probe := if uSz > 0 then uLabels[uSz - 1]! else 0
  let mut found : Option Nat := none
  for bi in unblocked do
    if uSz ≤ bi.lsize && (uSz == 0 || bi.lset.contains probe) && uLabels.all (fun k => bi.lset.contains k) then
      let b := bi.node
      let bSet := bi.lset
      -- Check `checkLocalModel`'s exact edge-target & incoming-edge obligations across
      -- `parent(u)` AND any non-child incoming edges into `u` (e.g. from merges).
      -- What the chain universals on `b` send back over the edge must have reached `up`.
      let chainsKept := fun (up uRole : Nat) => match chains? with
        | none => true
        | some chains => bi.chainStates.all fun x =>
          match chains.next x (cb.inverseRole.getD uRole uRole) with
          | some y => (s.chainAt.getD up {}).contains y
          | none => true
      let checkIn := fun (up uRole : Nat) =>
        let rup := s.find up
        if rup == u then true
        else
          let upSet := s.labels.getD rup {}
          let fwdOk := (cb.superRoles.getD uRole #[]).all fun r =>
            (cb.existTriggersByRole.getD r #[]).all fun (fId, exId, _) =>
              !bSet.contains fId || upSet.contains exId
          if !fwdOk then false
          else
            -- Self-loop blocking (`b == rup`) turns `uRole(b, u)` into a self-loop `uRole`
            -- (and its inverse `inv(uRole)`) on `b`.
            let selfLoopOk :=
              if b != rup then true
              else
                let uSups := cb.superRoles.getD uRole #[]
                let invR0 := cb.inverseRole.getD uRole uRole
                let invSups0 := cb.superRoles.getD invR0 #[]
                let charOk :=
                  uSups.all (fun r =>
                    (cb.irreflexive.getD r none).isNone &&
                    (cb.asymmetric.getD r none).isNone &&
                    (cb.disjointRoles.getD r #[]).all (fun (o, _) => !uSups.contains o && !invSups0.contains o)) &&
                  invSups0.all (fun r =>
                    (cb.irreflexive.getD r none).isNone &&
                    (cb.asymmetric.getD r none).isNone)
                charOk &&
                bi.negSelfs.all (fun r => !uSups.contains r && !invSups0.contains r) &&
                bi.allMaxRoles.all (fun sRole => !uSups.contains sRole && !invSups0.contains sRole) &&
                bi.minGe2.all (fun ρ => !uSups.contains ρ && !invSups0.contains ρ) &&
                bi.alls.all (fun (ρ', g') => (!uSups.contains ρ' && !invSups0.contains ρ') || bSet.contains g')
            if !selfLoopOk then false
            else if !chainsKept rup uRole then false
            else if !hasInverses then true
            else
              let invR := cb.inverseRole.getD uRole uRole
              let invSups := cb.superRoles.getD invR #[]
              bi.alls.all (fun (ρ', g') => !invSups.contains ρ' || upSet.contains g') &&
              bi.tightMaxs.all (fun (sRole, d) =>
                !invSups.contains sRole ||
                (!upSet.contains d && match cb.dualOf.getD d none with
                  | some nd => upSet.contains nd | none => false)) &&
              bi.predExs.all (fun (ρ, f) => invSups.contains ρ && upSet.contains f)
      let safe := (s.chainAt.getD u {}).all (s.chainAt.getD b {}).contains && match s.parent.getD u none with
        | none => !hasInverses
        | some (up, uRole) =>
          checkIn up uRole &&
          (s.inEdges.getD u #[]).all fun (er, src0) =>
            let rsrc := s.find src0
            -- Skip what `extractLocalGraph` leaves out: the other direction of an edge from `u` to a child or an
            -- individual, and an edge beside a more specific one from the same node.
            let isChildBack := match s.parent.getD rsrc none with
              | some (cp, _) => s.find cp == u
              | none => false
            let isIndividualBack := s.isNomNode.getD rsrc false && rsrc != s.find up &&
              (s.outEdges.getD u #[]).any fun (r, w0) =>
                s.find w0 == rsrc && (cb.superRoles.getD (cb.inverseRole.getD r r) #[]).contains er
            isChildBack || isIndividualBack || s.isImplied chains? rsrc u || checkIn rsrc er ||
              (s.inEdges.getD u #[]).any fun (r, src1) =>
                r != er && s.find src1 == rsrc && (cb.superRoles.getD r #[]).contains er &&
                  (!(cb.superRoles.getD er #[]).contains r || r < er)
      if safe then
        found := some b
        break
  match found with
  | some b => return { blockerOf := blockerOf.insert u b, unblocked }
  | none => return { blockerOf, unblocked := unblocked.push (mkBlockerInfo u blockerOf) }

/-- The blocked nodes among `act` with their blockers. -/
def computeBlocking (s : HState) (cb : ClauseBase) (chains? : Option ChainAuto) (act : Array Nat)
    (hasInverses : Bool) :
    Std.HashMap Nat Nat :=
  (act.foldl (init := {}) (s.scanBlocking cb chains? hasInverses)).blockerOf

/-- Collect all distinct active node representatives. -/
def activeNodes (s : HState) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for u in [0:s.rep.size] do
    if s.isActive u then
      out := out.push u
  return out

end HState

end Sabrina.OWL2.Hypertableau
