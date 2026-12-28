import Sabrina.Engines.Coupled.Step.Basic

/-! Open disjunctions on local nodes (priorities 1 and 3.5). -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Which disjunct of `j = l ⊔ r` to try first on `u` (`true`: the right one), and the state with the
alternation recorded. Critical-ABox searches alternate between nodes; a disjunct that would merge
two nominals, or repeat a nominal neighbour, goes last; otherwise the cached or saturated one leads. -/
def disjunctOrder (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache) (s : SatState)
    (u j l r : Nat) : Bool × SatState :=
  let t := c.table
  let lDupNom : Bool := match t.nodes.getD l .top with
    | .atom (.nom _ true) =>
      (s.inn[u]!).any fun (rIn, pSrc) =>
        pSrc < s.out.size && (s.out[pSrc]!).any fun e =>
          e.role == rIn && e.target != .localNode u &&
          (match e.target with
           | .localNode u' => u' < s.labels.size && (s.labels[u']!).contains l
           | .satNode v' => (sctx.st.labels.getD v' {}).contains l)
    | _ => false
  let isPosNom := fun (k : Nat) => match t.nodes.getD k .top with
    | .atom (.nom _ true) => true | _ => false
  let otherNom := fun (k : Nat) => (s.nodeNoms.getD u #[]).any fun j' =>
    j' != k && match sctx.st.nodeOf[j']? with
      | some r' => !(sctx.st.labels.getD r' {}).contains k
      | none => true
  let lMerges := isPosNom l && otherNom l
  let rMerges := isPosNom r && otherNom r
  let useAlt := !sctx.critNomRoot.isEmpty && !lDupNom && lMerges == rMerges
  let altFlip := if useAlt then s.disjParity.getD j false else false
  let prefRight :=
    if lDupNom then true
    else if lMerges != rMerges then lMerges
    else if useAlt then altFlip
    else match cache.disjPrefRight[j]? with
    | some b => b
    | none =>
      let lGood := match sctx.st.nodeOf[l]? with
        | some v => sctx.satActive.getD v false
        | none => false
      let rGood := match sctx.st.nodeOf[r]? with
        | some v => sctx.satActive.getD v false
        | none => false
      !lGood && rGood
  (prefRight, if useAlt then { s with disjParity := s.disjParity.insert j (!altFlip) } else s)

/-- Branch on the first open disjunction of the local nodes `lo ≤ u < hi`. -/
def branchDisjunctions (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache)
    (search : SearchFn) (deferChains : Bool) (lo hi : Nat) (s0 : SatState) (repairFuel rem : Nat) :
    Phase := Id.run do
  let mut s := s0
  let t := c.table
  let mut pos4 := max lo (s.loOf 1)
  for _ in [pos4:hi] do
    let u := s.nextDirty 1 pos4 (min hi (s.hiOf 1))
    if u ≥ min hi (s.hiOf 1) then break
    pos4 := u + 1
    if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 2) == 0 then continue
    let lab := s.labels[u]!
    for j in s.oblList[u]! do
      if let .disj l r := t.nodes.getD j .top then
        if !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
          if deferChains && s.chainDirty then
            match flushChains c sctx s repairFuel rem with
            | .done r => return .done r
            | .next s' _ => s := s'
          let (prefRight, sNext) := disjunctOrder c sctx cache s u j l r
          let (first, second) := if prefRight then (r, l) else (l, r)
          return .done (tryBoth search sctx rem repairFuel (sNext.addLabel c sctx u first)
            (fun _ => sNext.addLabel c sctx u second))
    if u < s.nodeDirty.size then
      s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 29) }
  return .next s rem

/-- The leaves of the disjunction tree `rootJ`, or none when it is too large. -/
def disjunctLeaves (c : CoreTBox p) (rootJ : Nat) : Array Nat := Id.run do
  let t := c.table
  let mut out : Array Nat := #[]
  let mut stk : Array Nat := #[rootJ]
  let mut steps := 0
  while !stk.isEmpty && steps < 32 do
    steps := steps + 1
    let cur := stk.back!
    stk := stk.pop
    match t.nodes.getD cur .top with
    | .disj l r => stk := stk.push r |>.push l
    | _ => out := out.push cur
  if !stk.isEmpty then return #[]
  return out

/-- Whether adding `d` to `u` cannot clash at once, judging also by what saturation derives from `d`. -/
def leafCompatible (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u : Nat) (lab : Std.HashSet Nat)
    (d : Nat) : Bool := Id.run do
  if !s.canAddLabel c sctx u d then return false
  if let some vd := sctx.origNodeOf[d]? then
    if vd < sctx.st.rep.size then
      if sctx.st.clashed.getD vd false then return false
      for k in sctx.st.labelList.getD vd #[] do
        if let some nk := sctx.dualOf.getD k none then
          if lab.contains nk then return false
  return true

/-- Open disjunctions (when `existBeforeDisj = true`, run after existentials
so deterministic existential + chain-universal propagation resolves forced choices first).
Flatten disjunction trees and apply MRV + unit propagation:
  0 surviving leaves → immediate `.clashed` (no chronological thrashing on unrelated nodes)
  1 surviving leaf   → deterministic batch unit propagation
  ≥2 surviving leaves → branch on the most constrained (fewest-leaves) open disjunction. -/
def branchFewestDisjuncts (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache)
    (search : SearchFn) (fastCommit : Bool) (lo hi : Nat) (s0 : SatState) (repairFuel rem0 : Nat) :
    Phase := Id.run do
  let mut s := s0
  let mut rem := rem0
  let t := c.table
  let mut unitAdds : Array (Nat × Nat) := #[]
  let mut bestChoice : Option (Nat × Nat × Array Nat) := none
  let mut bestCnt : Nat := 1000000
  let mut pos7 := max lo (s.loOf 1)
  for _ in [pos7:hi] do
    let u := s.nextDirty 1 pos7 (min hi (s.hiOf 1))
    if u ≥ min hi (s.hiOf 1) then break
    pos7 := u + 1
    if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 2) == 0 then continue
    let lab := s.labels[u]!
    let mut hasOpenU := false
    for j in s.oblList[u]! do
      if let .disj l r := t.nodes.getD j .top then
        if !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
          hasOpenU := true
          let rawLeaves := disjunctLeaves c j
          let leaves := if rawLeaves.isEmpty then #[l, r] else rawLeaves
          let mut surv : Array Nat := #[]
          for d in leaves do
            if leafCompatible c sctx s u lab d then
              surv := surv.push d
          if surv.isEmpty then
            return .done (.clashed, rem)
          else if surv.size == 1 then
            unitAdds := unitAdds.push (u, surv[0]!)
          else if surv.size < bestCnt then
            bestCnt := surv.size
            bestChoice := some (u, j, surv)
    if !hasOpenU && u < s.nodeDirty.size then
      s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 29) }
  if !unitAdds.isEmpty then
    let mut sU := s
    for (u, d) in unitAdds do
      sU := sU.addLabel c sctx u d
    return .done (.tail sU repairFuel, rem)
  if let some (uBest, jBest, survBest) := bestChoice then
    -- Order surviving leaves: prefer `satActive` leaves, respecting cached disjunct preference
    let mut goodLeaves : Array Nat := #[]
    let mut otherLeaves : Array Nat := #[]
    for d in survBest do
      let isGood := match (if sctx.reuseMode ≥ 2 then sctx.st.nodeOf[d]? else sctx.origNodeOf[d]?) with
        | some v => sctx.satActive.getD v false
        | none => false
      if isGood then goodLeaves := goodLeaves.push d else otherLeaves := otherLeaves.push d
    let mut ordered := goodLeaves ++ otherLeaves
    if cache.disjPrefRight[jBest]? == some true && ordered.size ≥ 2 then
      ordered := ordered.reverse
    for i in [0:ordered.size] do
      if rem == 0 then return .done (.incomplete, 0)
      let sD := s.addLabel c sctx uBest ordered[i]!
      if i + 1 == ordered.size then return .done (.last sD repairFuel, rem)
      let remBefore := rem
      let (rD, remD) := search sctx rem sD repairFuel
      rem := remD
      if let some r := rD.decides? then return .done (r, rem)
      match rD with
      | .clashed =>
        if fastCommit && remBefore - remD > 16 then return .done (.clashed, rem)
      | _ => return .done (.incomplete, rem)
    return .done (.clashed, rem)
  return .next s rem

end Sabrina.OWL2.SatGraph.Coupled
