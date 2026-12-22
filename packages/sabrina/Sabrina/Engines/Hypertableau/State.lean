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

/-- Return the largest choice-point ID in `d`, or `none` if `d` is empty. -/
def maxChoice? (d : DepSet) : Option Nat :=
  if !d.extra.isEmpty then
    some d.extra[d.extra.size - 1]!
  else if d.bits == 0 then
    none
  else Id.run do
    let mut hi := 63
    while hi > 0 do
      if (d.bits &&& ((1 : UInt64) <<< hi.toUInt64)) != 0 then
        return some hi
      hi := hi - 1
    return some 0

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
  | existsElim (u j wStart : Nat)
  | allElim (u w j ρ : Nat)
  | nomMerge (u w j : Nat)
  | introNom (a : Individual) (j : Nat)
  | aboxClass (u idx : Nat)
  | aboxObj (u w idx : Nat)
  | aboxSame (u idx : Nat)
  | aboxData (u idx : Nat) (isNeg : Bool)
  | dataImpliesStep (u j k : Nat)
  deriving Inhabited

/-- Highest node ID referenced anywhere in an `IntRefute` proof tree. -/
partial def intRefuteMaxNode : IntRefute → Nat
  | .clashBot u _ | .clashDual u _ _ | .clashSat u _ | .clashNeqSelf u
  | .clashIrref u _ | .clashSelfNeg u _ _ | .clashDiffInd u _ | .clashData u _ => u
  | .clashAsym u w _ | .clashDisj u w _ | .clashNegObj u w _ => max u w
  | .satTransfer u _ _ nxt | .addTop u _ nxt | .told u _ nxt
  | .conjElim u _ nxt | .conjIntro u _ _ _ nxt | .disjIntro u _ _ _ nxt
  | .selfIntro u _ _ nxt | .selfElim u _ _ nxt | .reflexiveEdge u _ nxt
  | .existsElim u _ nxt | .aboxClass u _ nxt | .aboxSame u _ nxt
  | .aboxData u _ _ nxt | .dataImpliesStep u _ _ nxt =>
    max u (intRefuteMaxNode nxt)
  | .introNom _ _ nxt => intRefuteMaxNode nxt
  | .existIntro u w _ _ _ nxt | .roleSub u w _ _ nxt | .roleInv u w _ nxt
  | .allElim u w _ _ nxt | .nomMerge u w _ nxt | .aboxObj u w _ nxt =>
    max (max u w) (intRefuteMaxNode nxt)
  | .roleChain ns _ _ nxt =>
    ns.foldl max (intRefuteMaxNode nxt)
  | .disjElim u _ l r | .choose u _ _ l r =>
    max u (max (intRefuteMaxNode l) (intRefuteMaxNode r))
  | .maxMerge u _ ws _ brs =>
    let m1 := ws.foldl max u
    brs.foldl (init := m1) fun acc (wa, wb, pf) =>
      max acc (max (max wa wb) (intRefuteMaxNode pf))

/-- Highest node ID referenced by a single `HStep`. -/
def HStep.maxNode : HStep → Nat
  | .satTransfer u .. | .addTop u .. | .told u .. | .conjElim u ..
  | .conjIntro u .. | .disjIntro u .. | .selfIntro u .. | .selfElim u ..
  | .reflexiveEdge u .. | .existsElim u .. | .aboxClass u .. | .aboxSame u ..
  | .aboxData u .. | .dataImpliesStep u .. => u
  | .existIntro u w .. | .roleSub u w .. | .roleInv u w ..
  | .allElim u w .. | .nomMerge u w .. | .aboxObj u w .. => max u w
  | .roleChain ns .. => ns.foldl max 0
  | .introNom .. => 0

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
  | .existsElim u j _ => .existsElim u j acc
  | .allElim u w j ρ => .allElim u w j ρ acc
  | .nomMerge u w j => .nomMerge u w j acc
  | .introNom a j => .introNom a j acc
  | .aboxClass u idx => .aboxClass u idx acc
  | .aboxObj u w idx => .aboxObj u w idx acc
  | .aboxSame u idx => .aboxSame u idx acc
  | .aboxData u idx isNeg => .aboxData u idx isNeg acc
  | .dataImpliesStep u j k => .dataImpliesStep u j k acc

/-- Wrap an `IntRefute` leaf with all logged linear steps in forward order. -/
def wrapHSteps (steps : Array (HStep × DepSet)) (leaf : IntRefute) : IntRefute :=
  steps.foldr (init := leaf) fun (step, _) acc => wrapOneHStep step acc

/-- Proof-valid dependency-filtered wrapper with node-liveness pruning:
    walks `steps` right-to-left tracking `(pf, allAlloc, keepDeps, maxN)`:
    - An `existsElim u j wStart` step is ONLY retained if `maxN ≥ wStart` (i.e. some kept step
      or leaf references a node ID `≥ wStart`); unused existential subtrees are dropped without
      contaminating `allAlloc`, unlocking true backjumping across unrelated existential branches!
    - `nomMerge` / `introNom` are always retained; other linear steps are retained iff
      `dep ⊆ keepDeps`, updating `maxN` whenever kept so every node they touch stays live. -/
def wrapHStepsFiltered (steps : Array (HStep × DepSet)) (clashDeps allocDeps0 : DepSet)
    (leaf : IntRefute) : IntRefute × DepSet :=
  let keep0 := DepSet.union clashDeps allocDeps0
  let maxN0 := intRefuteMaxNode leaf
  let (pf, allAlloc, _, _) := steps.foldr (init := (leaf, allocDeps0, keep0, maxN0))
    fun (step, dep) (accPf, accAlloc, accKeep, maxN) =>
      match step with
      | .existsElim u j wStart =>
        if maxN ≥ wStart then
          let alloc' := DepSet.union accAlloc dep
          let keep' := DepSet.union accKeep dep
          (.existsElim u j accPf, alloc', keep', max maxN u)
        else
          (accPf, accAlloc, accKeep, maxN)
      | .nomMerge .. | .introNom .. =>
        let alloc' := DepSet.union accAlloc dep
        let keep' := DepSet.union accKeep dep
        (wrapOneHStep step accPf, alloc', keep', max maxN step.maxNode)
      | _ =>
        if dep.isSubsetOf accKeep then
          (wrapOneHStep step accPf, accAlloc, accKeep, max maxN step.maxNode)
        else
          (accPf, accAlloc, accKeep, maxN)
  (pf, allAlloc)

/-! ### 3. Flat Completion-Graph State (`HState`) -/

/-- Flat `Nat`-indexed completion graph for `E-HYP`. -/
structure HState where
  rep : Array Nat := #[0]
  parent : Array (Option (Nat × Nat)) := #[none]     -- u ↦ some (parent, incomingRole)
  depth : Array Nat := #[0]
  isRoot : Array Bool := #[true]
  isNomNode : Array Bool := #[false]
  labels : Array (Std.HashSet Nat) := #[{}]
  labelList : Array (Array Nat) := #[#[]]
  labelDeps : Std.HashMap (Nat × Nat) DepSet := {}
  outEdges : Array (Array (Nat × Nat)) := #[#[]]       -- u ↦ #[(ρ, w)]
  inEdges : Array (Array (Nat × Nat)) := #[#[]]        -- w ↦ #[(ρ, u)]
  edgeSet : Std.HashSet (Nat × Nat × Nat) := {}
  edgeDeps : Std.HashMap (Nat × Nat × Nat) DepSet := {}
  negs : Std.HashSet (Nat × Nat) := {}
  negDeps : Std.HashMap (Nat × Nat) DepSet := {}
  nomCanonical : Std.HashMap Nat Nat := {}             -- nomConceptId ↦ canonical node u
  expanded : Std.HashSet (Nat × Nat) := {}             -- (u, exist/min/disj/all id) already fired
  delegated : Std.HashMap (Nat × Nat) (Nat × Nat × Nat × Nat × Nat) := {} -- (u, existId) ↦ (ρ, f, satNodeV, uLabSz, uOutSz)
  transferred : Std.HashSet (Nat × Nat) := {}          -- (u, satNode) already transferred
  clauseFired : Std.HashSet (Nat × Nat) := {}          -- (u, clauseId) already fired
  labelQ : Array (Nat × Nat) := #[]
  labelQHead : Nat := 0
  edgeQ : Array (Nat × Nat × Nat) := #[]
  edgeQHead : Nat := 0
  steps : Array (HStep × DepSet) := #[]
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
  s.labelDeps.getD (u, k) DepSet.empty

@[inline] def edgeDep (s : HState) (ρ u w : Nat) : DepSet :=
  s.edgeDeps.getD (ρ, u, w) DepSet.empty

@[inline] def hasEdge (s : HState) (ρ u w : Nat) : Bool :=
  s.edgeSet.contains (ρ, u, w)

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

def addFreshNode (s : HState) (par : Nat) (inRole : Nat) (root : Bool := false) : HState × Nat :=
  let u := s.rep.size
  let d := if root then 0 else s.depth.getD par 0 + 1
  ({ s with
      rep := s.rep.push u
      parent := s.parent.push (if root then none else some (par, inRole))
      depth := s.depth.push d
      isRoot := s.isRoot.push root
      isNomNode := s.isNomNode.push false
      labels := s.labels.push {}
      labelList := s.labelList.push #[]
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
        labelDeps := s.labelDeps.insert (u, k) dep
        labelQ := s.labelQ.push (u, k) }, true)

def addEdge (s : HState) (ρ u w : Nat) (dep : DepSet) : HState × Bool :=
  let u := s.find u
  let w := s.find w
  if u ≥ s.rep.size || w ≥ s.rep.size then (s, false)
  else if s.edgeSet.contains (ρ, u, w) then (s, false)
  else
    ({ s with
        outEdges := s.outEdges.modify u (·.push (ρ, w))
        inEdges := s.inEdges.modify w (·.push (ρ, u))
        edgeSet := s.edgeSet.insert (ρ, u, w)
        edgeDeps := s.edgeDeps.insert (ρ, u, w) dep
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
  if s.expanded.contains (u, j) then (s, false)
  else ({ s with expanded := s.expanded.insert (u, j) }, true)

def setDelegated (s : HState) (u j ρ f v : Nat) : HState :=
  { s with delegated := s.delegated.insert (u, j) (ρ, f, v, (s.labelList.getD u #[]).size, (s.outEdges.getD u #[]).size) }

def clearDelegated (s : HState) (u j : Nat) : HState :=
  { s with delegated := s.delegated.erase (u, j) }

def markTransferred (s : HState) (u j : Nat) : HState × Bool :=
  if s.transferred.contains (u, j) then (s, false)
  else ({ s with transferred := s.transferred.insert (u, j) }, true)

def markClauseFired (s : HState) (u clId : Nat) : HState × Bool :=
  if s.clauseFired.contains (u, clId) then (s, false)
  else ({ s with clauseFired := s.clauseFired.insert (u, clId) }, true)

/-- Merge `drop` into `keep` (exact match for `RBranch.mergeNodes keep drop`), copying labels
    and incident edges into `keep` with merged dependency sets. -/
def mergeInto (s : HState) (keep drop : Nat) (dep : DepSet) : HState := Id.run do
  let keep := s.find keep
  let drop := s.find drop
  if keep == drop then return s
  let mut st := { s with rep := s.rep.set! drop keep }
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

/-- Precomputed per-blocker obligation summary so `computeBlocking` never rescans
    `b`'s full `labelList × outEdges` for every candidate node `u`. -/
private structure BlockerInfo where
  node : Nat
  lset : Std.HashSet Nat
  lsize : Nat
  alls : Array (Nat × Nat)           -- `(ρ', g')` from `allInfo` on `b`
  tightMaxs : Array (Nat × Nat)      -- `(sRole, d)` from `maxInfo` on `b` where `b` is actually tight (or `cnt == 0`)
  allMaxRoles : Array Nat            -- all `sRole` from `maxInfo` on `b` (for self-loop guard only)
  minGe2 : Array Nat                 -- `ρ` from `minInfo` with `cnt ≥ 2` on `b`
  negSelfs : Array Nat               -- `r` from `negSelfInfo` on `b`
  predExs : Array (Nat × Nat)        -- `(ρ, f)` existentials on `b` lacking a forward witness

/-- Compute HermiT-style directly-unblocked core/anywhere blocking for all active nodes in
    ascending ID order:
    - Subset condition `L(u) ⊆ L(b)` against an earlier directly-unblocked non-nominal node `b < u`.
    - Forward `existTriggersByRole` safety on incoming edges.
    - Inverse `all`, tight-only `maxTightParent`, and `PredSome` safety when `hasInverses`. -/
def computeBlocking (s : HState) (cb : ClauseBase) (act : Array Nat) (hasInverses : Bool) :
    Std.HashMap Nat Nat := Id.run do
  let mut blockerOf : Std.HashMap Nat Nat := {}
  let mut unblocked : Array BlockerInfo := #[]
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
        let isBack := (rw < b) || match bPar? with
          | some (bp, bRole) =>
            s.find bp == rw && (cb.superRoles.getD (cb.inverseRole.getD bRole bRole) #[]).contains er
          | none => false
        if !isBack then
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
      return ({ node := b, lset := bSet, lsize := bSet.size, alls, tightMaxs, allMaxRoles, minGe2, negSelfs, predExs } : BlockerInfo)
  for u in act do
    if s.isRoot.getD u false || s.isNomNode.getD u false then
      if !(s.isNomNode.getD u false) then
        unblocked := unblocked.push (mkBlockerInfo u blockerOf)
      continue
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
        let safe := match s.parent.getD u none with
          | none => !hasInverses
          | some (up, uRole) =>
            checkIn up uRole &&
            (s.inEdges.getD u #[]).all fun (er, src0) =>
              let rsrc := s.find src0
              -- Skip synthetic inverse back-edges from children of `u` (those won't be emitted in `LocalGraph`).
              let isChildBack := match s.parent.getD rsrc none with
                | some (cp, _) => s.find cp == u
                | none => false
              isChildBack || checkIn rsrc er
        if safe then
          found := some b
          break
    match found with
    | some b => blockerOf := blockerOf.insert u b
    | none => unblocked := unblocked.push (mkBlockerInfo u blockerOf)
  return blockerOf

/-- Collect all distinct active node representatives. -/
def activeNodes (s : HState) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for u in [0:s.rep.size] do
    if s.isActive u then
      out := out.push u
  return out

end HState

end Sabrina.OWL2.Hypertableau
