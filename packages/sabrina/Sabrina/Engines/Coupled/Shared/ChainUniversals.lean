import Sabrina.Engines.Coupled.Shared.State

/-! Chain universals over a whole shared model: which labels they add, and which grafts they break. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- The role automaton as a flat table when it is small enough, with `0` for no transition. -/
structure ChainSteps where
  auto : RoleAuto
  stride : Nat
  numRoles : Nat
  useFlat : Bool
  flat : Array Nat

def ChainSteps.build (sctx : CoupledSearchCtx) (auto : RoleAuto) : ChainSteps :=
  let stride := max 1 auto.numStates
  let numRoles := sctx.ix.superRoles.size
  let useFlat := numRoles > 0 && stride * numRoles ≤ 2_000_000
  { auto, stride, numRoles, useFlat
    flat :=
      if useFlat then Id.run do
        let mut arr := Array.replicate (stride * numRoles) 0
        for q in [0:stride] do
          for (a, q') in auto.step.getD q {} do
            if a < numRoles then arr := arr.set! (q * numRoles + a) (q' + 1)
        return arr
      else #[] }

@[inline] def ChainSteps.step (st : ChainSteps) (q r : Nat) : Option Nat :=
  if st.useFlat && r < st.numRoles then
    let v := st.flat[q * st.numRoles + r]!
    if v == 0 then none else some (v - 1)
  else (st.auto.step.getD q {})[r]?

/-- Neighbours in both directions, without clashed nodes: local ones with the role towards them, and
grafts. -/
def SharedState.chainNeighbours (sctx : CoupledSearchCtx) (s : SharedState) (m : Nat) :
    Array (Array (Nat × Nat)) × Array (Array (Nat × Nat)) := Id.run do
  let mut locAdj : Array (Array (Nat × Nat)) := Array.replicate m #[]
  let mut satAdj : Array (Array (Nat × Nat)) := Array.replicate m #[]
  for u in [0:m] do
    if s.bad.getD u true then continue
    let mut ls : Array (Nat × Nat) := #[]
    let mut ss : Array (Nat × Nat) := #[]
    for e in s.out[u]! do
      match e.target with
      | .localNode w => if w < m && !s.bad.getD w true then ls := ls.push (e.role, w)
      | .satNode v => ss := ss.push (e.role, v)
    for (rIn, w) in s.inn[u]! do
      if w < m && !s.bad.getD w true then ls := ls.push (sctx.ix.inverse.getD rIn rIn, w)
    for a in s.loops[u]! do
      ls := ls.push (a, u)
    if !ls.isEmpty then locAdj := locAdj.set! u ls
    if !ss.isEmpty then satAdj := satAdj.set! u ss
  return (locAdj, satAdj)

/-- What chain universals ask of a shared model. -/
structure ChainDemands where
  /-- Labels `(node, concept)` to add. -/
  adds : Array (Nat × Nat) := #[]
  /-- Saturation nodes that need local copies, because a chain adds to their labels. -/
  copies : Array Nat := #[]
  copySeen : Std.HashSet Nat := {}
  badNodes : Array Nat := #[]

/-- Ask for a local copy of the graft `v` of `u`, if there is room. -/
def ChainDemands.copy (d : ChainDemands) (room u v : Nat) : ChainDemands :=
  if d.copySeen.contains v then d
  else if d.copies.size < room then
    { d with copySeen := d.copySeen.insert v, copies := d.copies.push v }
  else { d with badNodes := d.badNodes.push u }

/-- The universals `∀ρ'.g'` in play, each with the packed `(node, state)` pairs its search starts from.
A universal is keyed by `ρ' * stride + g'`. -/
structure ChainSeeds where
  index : Std.HashMap Nat Nat := {}
  keys : Array Nat := #[]
  seeds : Array (Array Nat) := #[]

def ChainSeeds.add (cs : ChainSeeds) (key packed : Nat) : ChainSeeds :=
  match cs.index[key]? with
  | some i => { cs with seeds := cs.seeds.modify i (·.push packed) }
  | none => { index := cs.index.insert key cs.keys.size, keys := cs.keys.push key,
              seeds := cs.seeds.push #[packed] }

/-- Whether saturation already carries universal `key` in state `q` through graft `v`. -/
@[inline] def graftCarries (sctx : CoupledSearchCtx) (v key q : Nat) : Bool :=
  checkArrMemSorted (· < ·) sctx.ctx.visByNode (sctx.ctx.stCanonArr.getD v v)
    (key * sctx.ctx.visNodeStrideQ + q)

/-- First steps of the universals in the label of `u`. -/
def seedOwnUniversals (sctx : CoupledSearchCtx) (st : ChainSteps) (room : Nat) (wanted : Nat → Bool)
    (alls : Array (Nat × Nat)) (lab : Std.HashSet Nat) (locU satU : Array (Nat × Nat)) (u : Nat)
    (d0 : ChainDemands) (cs0 : ChainSeeds) : ChainDemands × ChainSeeds := Id.run do
  let mut d := d0
  let mut cs := cs0
  if locU.isEmpty && satU.isEmpty then return (d, cs)
  for (ρ', g') in alls do
    let q0 := st.auto.init.getD ρ' 0
    if st.auto.nullable.getD q0 false && !lab.contains g' then d := { d with adds := d.adds.push (u, g') }
    if !st.useFlat && (st.auto.step.getD q0 {}).isEmpty then continue
    let key := ρ' * sctx.ctx.visNodeStrideG + g'
    if !wanted key then continue
    for (r, v) in satU do
      if let some q' := st.step q0 r then
        if !graftCarries sctx v key q' then
          -- A named graft cannot be copied, and without room nothing can: `u` fails.
          if sctx.ctx.stHasNom.getD v false || d.copies.size ≥ room then
            return ({ d with badNodes := d.badNodes.push u }, cs)
          d := d.copy room u v
    for (a, w) in locU do
      if let some q' := st.step q0 a then cs := cs.add key (w * st.stride + q')
  return (d, cs)

/-- Steps back into `u` of the universals that saturation carries on the grafts of `u`. -/
def seedFromGrafts (sctx : CoupledSearchCtx) (st : ChainSteps) (wanted : Nat → Bool)
    (satU : Array (Nat × Nat)) (u : Nat) (cs0 : ChainSeeds) : ChainSeeds := Id.run do
  let mut cs := cs0
  for (r, v) in satU do
    let cv := sctx.ctx.stCanonArr.getD v v
    let a := sctx.ix.inverse.getD r r
    for (ρ', g') in sctx.ctx.stChainAlls.getD cv #[] do
      let key := ρ' * sctx.ctx.visNodeStrideG + g'
      if wanted key then
        if let some q' := st.step (st.auto.init.getD ρ' 0) a then cs := cs.add key (u * st.stride + q')
    for x in sctx.ctx.visByNode.getD cv #[] do
      if let some q' := st.step (x % sctx.ctx.visNodeStrideQ) a then
        let key := x / sctx.ctx.visNodeStrideQ
        if wanted key then cs := cs.add key (u * st.stride + q')
  return cs

/-- A breadth-first frontier that takes each packed pair once: marks in a bitmap when the pairs are few
enough, else in a hash set. -/
structure ChainFrontier where
  useBits : Bool
  bits : ByteArray
  seen : Std.HashSet Nat := {}
  queue : Array Nat := Array.mkEmpty 256

def ChainFrontier.empty (numPairs : Nat) : ChainFrontier :=
  let useBits := numPairs ≤ 128_000_000
  { useBits
    bits := if useBits then Id.run do
        let size := (numPairs + 7) / 8
        let mut ba := ByteArray.emptyWithCapacity size
        for _ in [0:size] do ba := ba.push 0
        return ba
      else ByteArray.empty }

@[inline] def ChainFrontier.push (fr : ChainFrontier) (pk : Nat) : ChainFrontier :=
  if fr.useBits then
    let i := pk >>> 3
    let mask : UInt8 := (1 : UInt8) <<< (pk &&& 7).toUInt8
    let b := fr.bits.get! i
    if (b &&& mask) == 0 then { fr with bits := fr.bits.set! i (b ||| mask), queue := fr.queue.push pk }
    else fr
  else if fr.seen.contains pk then fr
  else { fr with seen := fr.seen.insert pk, queue := fr.queue.push pk }

def ChainFrontier.clear (fr : ChainFrontier) : ChainFrontier :=
  if fr.useBits then
    { fr with bits := fr.queue.foldl (fun bits pk => bits.set! (pk >>> 3) 0) fr.bits, queue := #[] }
  else { fr with seen := {}, queue := #[] }

/-- What one task finds: labels to add, grafts to copy `(node, graft)`, and failed nodes. -/
structure ChainFindings where
  adds : Array (Nat × Nat) := #[]
  copies : Array (Nat × Nat) := #[]
  copySeen : Std.HashSet (Nat × Nat) := {}
  bads : Array Nat := #[]

/-- Follow the universals `lo … hi-1` through the model. Labels are compared only with those of the
saturation: a task must not hold the labels of the model, which are updated in place later. -/
def followUniversals (sctx : CoupledSearchCtx) (st : ChainSteps) (critNodes : Array Nat)
    (locAdj satAdj : Array (Array (Nat × Nat))) (cs : ChainSeeds) (lo hi : Nat) : ChainFindings := Id.run do
  let mut res : ChainFindings := {}
  let mut fr := ChainFrontier.empty (locAdj.size * st.stride)
  for i in [lo:hi] do
    let key := cs.keys[i]!
    let g' := key % sctx.ctx.visNodeStrideG
    for pk in cs.seeds[i]! do fr := fr.push pk
    let mut h := 0
    while h < fr.queue.size do
      let pk := fr.queue[h]!
      h := h + 1
      let u := pk / st.stride
      let q := pk % st.stride
      if st.auto.nullable.getD q false then
        if !(u < critNodes.size && (sctx.st.labels.getD (critNodes[u]!) {}).contains g') then
          res := { res with adds := res.adds.push (u, g') }
      let mut failed := false
      for (r, v) in satAdj[u]! do
        if let some q' := st.step q r then
          if !graftCarries sctx v key q' then
            if sctx.ctx.stHasNom.getD v false then
              res := { res with bads := res.bads.push u }
              failed := true; break
            if !res.copySeen.contains (u, v) then
              res := { res with copySeen := res.copySeen.insert (u, v), copies := res.copies.push (u, v) }
      if failed then continue
      for (a, w) in locAdj[u]! do
        if let some q' := st.step q a then fr := fr.push (w * st.stride + q')
    fr := fr.clear
  return res

/-- Follow all chain universals of the model, or only those in `only?`, in parallel. At most `room` new
nodes fit. -/
def SharedState.chainDemands (sctx : CoupledSearchCtx) (auto : RoleAuto) (g : SharedCtx) (s : SharedState)
    (only? : Option (Std.HashSet Nat)) : ChainDemands := Id.run do
  let m := s.rep.size
  let room := g.maxNodes - m
  let st := ChainSteps.build sctx auto
  let wanted := fun key => match only? with | none => true | some ks => ks.contains key
  let (locAdj, satAdj) := s.chainNeighbours sctx m
  let hasSatChains := !sctx.ctx.stChainAlls.isEmpty || !sctx.ctx.visByNode.isEmpty
  let mut d : ChainDemands := {}
  let mut cs : ChainSeeds := {}
  for u in [0:m] do
    if s.bad.getD u true then continue
    let failedBefore := d.badNodes.size
    let alls := s.affAlls.getD u #[]
    if !alls.isEmpty then
      (d, cs) := seedOwnUniversals sctx st room wanted alls (s.labels[u]!) locAdj[u]! satAdj[u]! u d cs
    if hasSatChains && d.badNodes.size == failedBefore then
      cs := seedFromGrafts sctx st wanted satAdj[u]! u cs
  let total := cs.keys.size
  if total == 0 then return d
  let seeds := cs
  let findings : Array ChainFindings :=
    if total < 32 then #[followUniversals sctx st g.critNodes locAdj satAdj seeds 0 total]
    else Id.run do
      let chunks := 8
      let size := (total + chunks - 1) / chunks
      let mut tasks : Array (Task ChainFindings) := #[]
      for k in [0:chunks] do
        let lo := k * size
        let hi := min total (lo + size)
        if lo < hi then
          tasks := tasks.push (Task.spawn fun _ =>
            followUniversals sctx st g.critNodes locAdj satAdj seeds lo hi)
      return tasks.map Task.get
  for found in findings do
    for (u, k) in found.adds do
      if !(s.labels[u]!).contains k then d := { d with adds := d.adds.push (u, k) }
    d := { d with badNodes := d.badNodes ++ found.bads }
    for (u, v) in found.copies do d := d.copy room u v
  return d

end Sabrina.OWL2.SatGraph.Coupled
