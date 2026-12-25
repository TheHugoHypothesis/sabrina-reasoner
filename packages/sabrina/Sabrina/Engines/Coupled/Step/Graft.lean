import Sabrina.Engines.Coupled.Step.Basic

/-! Witnessing an existential on the saturation graph or on a cached model instead of a new node. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Whether an edge on `ρ` to the hub `vHub` keeps every chain universal in the graph satisfied. -/
def hubChainSafe (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (ρ vHub : Nat) : Bool :=
  let t := c.table
  let cv := sctx.ctx.stCanonArr.getD vHub vHub
  match sctx.ctx.auto? with
  | none => true
  | some auto =>
      !s.chainLabs.any fun (_, jj) =>
        match t.nodes.getD jj .top with
        | .all ρ' g' =>
          if sctx.ctx.affSet.contains ρ' then
            match (auto.step.getD (auto.init.getD ρ' 0) {})[ρ]? with
            | some q' => !(sctx.ctx.visByPair.getD (ρ', g') {}).contains (cv, q')
            | none => false
          else false
        | _ => false

/-- The disjunction `f` is, or is told to imply. -/
def toldDisjunction? (c : CoreTBox p) (sctx : CoupledSearchCtx) (f : Nat) : Option Nat :=
  let t := c.table
  match t.nodes.getD f .top with
  | .disj .. => some f
  | _ => (sctx.tboxByLhs.getD f #[]).findSome? fun (rhs, _) =>
      match t.nodes.getD rhs .top with
      | .disj .. => some rhs
      | _ => none

/-- Whether grafting onto saturation node `v` cannot overflow an at-most of `u` through a filler that
`v` got only from a disjunction choice of a shared model. -/
def graftSafeForMax (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u ρ f : Nat) (hasRelMax : Bool)
    (v : Nat) : Bool :=
  let t := c.table
  let sup := sctx.ix.superRoles.getD ρ #[]
  if !hasRelMax || v < sctx.origNodeCount then true
  else
    let vLab := sctx.st.labels.getD v {}
    let origLab := match sctx.origNodeOf[f]? with
      | some v0 => sctx.st.labels.getD v0 {}
      | none => {}
    (s.labelList[u]!).all fun jj =>
      match t.nodes.getD jj .top with
      | .max _ sRole d =>
        if sup.contains sRole && vLab.contains d && !origLab.contains d then false
        else true
      | _ => true

/-- Point `u` at saturation node `v`, adding the labels `v` needs back on `u`. -/
def SatState.attachSat (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u ρ f cnt v : Nat)
    (backNeed : Array Nat) (deferChains : Bool) : SatState := Id.run do
  let mut s1 := s.addEdge c sctx u ρ f cnt (.satNode v)
  for g' in backNeed do
    s1 := s1.addLabel c sctx u g'
  return s1.propagate c sctx (!deferChains)

/-- Witness `ρ.f` at `u` on the saturation graph, or by inlining a cached model (strategies A to C): the first change
of the state that `take` accepts. -/
def graftWitness? {α : Type} (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache)
    (s : SatState) (u ρ f cnt : Nat) (fromSome hasRelMax deferChains : Bool)
    (take : (SatState → SatState) → Option α) : Option α := Id.run do
  let t := c.table
  let edges := s.out[u]!
  let safeForMax := graftSafeForMax c sctx s u ρ f hasRelMax
  -- Strategy A: Canonical `.satNode v` graft via `st.nodeOf[f]`
  if let some v := sctx.st.nodeOf[f]? then
    if (sctx.reuseMode ≥ 2 || v < sctx.origNodeCount) && safeForMax v then
      if let some backNeed := checkSatGraft c sctx s u ρ f cnt v then
        if let some r := take (·.attachSat c sctx u ρ f cnt v backNeed deferChains) then return some r
  -- Strategy A-oneOf: If `f` (or a told disjunct of `f`) is an `ObjectOneOf` nominal
  -- disjunction, graft a `count := 1` edge directly onto an active `.satNode` of one of
  -- its nominal leaves not yet targeted by `u` on `ρ`, instead of allocating local nodes
  -- that would re-expand the nominal's ABox neighborhood.
  if cnt ≥ 2 && sctx.hasNomInDisj && !sctx.negObjByRole.isEmpty && sctx.critNomRoot.isEmpty && sctx.st.rep.size ≤ 2000 then
    if let some dRoot := toldDisjunction? c sctx f then
      let nomCand? : Option (Nat × Array Nat) := Id.run do
        let mut stk : Array Nat := #[dRoot]
        let mut steps := 0
        while !stk.isEmpty && steps < 256 do
          steps := steps + 1
          let cur := stk.back!
          stk := stk.pop
          match t.nodes.getD cur .top with
          | .disj l r =>
            stk := stk.push r
            stk := stk.push l
          | .atom (.nom _ true) =>
            if let some v := sctx.st.nodeOf[cur]? then
              if sctx.satActive.getD v false && safeForMax v &&
                  !edges.any (fun e => e.target == .satNode v &&
                    (sctx.ix.superRoles.getD e.role #[]).contains ρ) then
                let vLab := sctx.st.labels.getD v {}
                if vLab.contains f then
                  if let some backNeed := checkSatGraft c sctx s u ρ f 1 v then
                    return some (v, backNeed)
          | _ => pure ()
        return none
      if let some (v, backNeed) := nomCand? then
        if let some r := take (·.attachSat c sctx u ρ f 1 v backNeed deferChains) then return some r
  -- Strategy A-hub: Graft onto a stacked hub `.satNode` (full hub or safe slice)
  if sctx.reuseMode ≥ 2 && fromSome && cnt == 1 && !hasRelMax && !sctx.hubSatNodes.isEmpty then
    for vHub in sctx.hubSatNodes do
      let vHubLab := sctx.st.labels.getD vHub {}
      if vHubLab.contains f && safeForMax vHub && hubChainSafe c sctx s ρ vHub then
        if let some backNeed := checkSatGraft c sctx s u ρ f 1 vHub then
          if let some r := take (·.attachSat c sctx u ρ f 1 vHub backNeed deferChains) then return some r
  -- Strategy B: Scoped `.satNode v` graft via `st.out` of any saturation node whose label `u` carries
  let mut scopedTarget? : Option (Nat × Array Nat) := none
  for k in s.labelList[u]! do
    if scopedTarget?.isSome then break
    if let some vk := sctx.origNodeOf[k]? then
      for eSt in sctx.st.out.getD vk #[] do
        if eSt.role == ρ && eSt.filler == f && (sctx.reuseMode ≥ 2 || eSt.target < sctx.origNodeCount) &&
            safeForMax eSt.target then
          if let some backNeed := checkSatGraft c sctx s u ρ f cnt eSt.target then
            scopedTarget? := some (eSt.target, backNeed)
            break
  if let some (vSc, backNeed) := scopedTarget? then
    if let some r := take (·.attachSat c sctx u ρ f cnt vSc backNeed deferChains) then return some r
  -- Strategy C: Inline a cached certified `LocalGraph` from `cache.byNode`
  if sctx.reuseMode ≥ 2 then
    if let some v := sctx.origNodeOf[f]? then
      if let some subG := cache.byNode[v]? then
        return take fun s => match tryInlineSubGraph c sctx s u ρ f cnt subG with
          | some s1 => s1
          | none => { SatState.empty with clashed := true }
  return none

end Sabrina.OWL2.SatGraph.Coupled
