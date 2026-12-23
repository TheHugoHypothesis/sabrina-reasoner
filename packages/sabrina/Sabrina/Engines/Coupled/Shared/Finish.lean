import Sabrina.Engines.Coupled.Shared.Hygiene

/-! Turning a finished shared state into a local model. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Mark the named nodes that disagree with a node overriding one of their individuals. -/
def SharedState.agreeWithOverrides (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState)
    (overrides : Std.HashMap Nat Nat) : SharedState := Id.run do
  let mut s := s0
  if overrides.isEmpty then return s
  for u in [0:s.rep.size] do
    if s.bad.getD u true || !s.hasNom.getD u false then continue
    for j in s.labelList[u]! do
      if let .atom (.nom _ true) := c.table.nodes.getD j .top then
        if let some w := (sctx.st.nodeOf[j]?).bind (overrides[·]?) then
          if s.bad.getD w true || (w != u && !s.sameLabel u w) then
            s := s.fail u; break
  return s

/-- Whether an edge `ρ` from `u` can point at the local node `w` as both labels stand. -/
def SharedState.edgeFits (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (u ρ w : Nat) : Bool :=
  let t := c.table
  let sup := sctx.ix.superRoles.getD ρ #[]
  let invSups := sctx.ix.superRoles.getD (sctx.ix.inverse.getD ρ ρ) #[]
  let labU := s.labels[u]!
  let labW := s.labels[w]!
  let exists_ := fun (roles : Array Nat) (target source : Std.HashSet Nat) => roles.all fun r =>
    sctx.ctx.affSet.contains r ||
    (sctx.ctx.existByRole.getD r #[]).all fun (ff, kk) => !target.contains ff || source.contains kk
  !s.hasMaxNode.contains w &&
  (s.labelList[w]!).all (fun j => match t.nodes.getD j .top with
    | .all ρ' g' => !invSups.contains ρ' || labU.contains g'
    | .max _ sRole _ => !invSups.contains sRole
    | _ => true) &&
  (s.labelList[u]!).all (fun j => match t.nodes.getD j .top with
    | .all ρ' g' => !sup.contains ρ' || labW.contains g'
    | _ => true) &&
  exists_ sup labW labU && exists_ invSups labU labW

/-- Point edges to overridden saturation nodes at the overriding local nodes. A node that still needs a
saturation node which the overrides take out of use fails. The back links `inn` are not kept. -/
def SharedState.redirectToOverrides (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState)
    (overrides : Std.HashMap Nat Nat) : SharedState := Id.run do
  let mut s := s0
  let mut unused : Std.HashSet Nat := {}
  for (r, _) in overrides do
    unused := unused.insert r
    for v in sctx.ctx.stNomUsers.getD r #[] do unused := unused.insert v
  if unused.isEmpty then return s
  for u in [0:s.rep.size] do
    if s.bad.getD u true then continue
    let mut edges : Array LocalEdge := Array.mkEmpty (s.out[u]!).size
    let mut ok := true
    for e in s.out[u]! do
      match e.target with
      | .localNode _ => edges := edges.push e
      | .satNode v =>
        if !unused.contains v then edges := edges.push e
        else match overrides[v]? with
          | some w =>
            if !s.bad.getD w true && s.edgeFits c sctx u e.role w then
              edges := edges.push { e with target := .localNode w }
            else ok := false; break
          | none => ok := false; break
    s := if ok then { s with out := s.out.set! u edges } else s.fail u
  return s

/-- Mark every node with an edge to a failed node, transitively. -/
def SharedState.failBackwards (s0 : SharedState) : SharedState := Id.run do
  let mut s := s0
  let m := s.rep.size
  let mut sources : Array (Array Nat) := Array.replicate m #[]
  let mut queue : Array Nat := #[]
  for u in [0:m] do
    if s.bad.getD u true then queue := queue.push u
    else
      for e in s.out[u]! do
        if let .localNode w := e.target then sources := sources.modify w (·.push u)
  let mut h := 0
  while h < queue.size do
    for u in sources[queue[h]!]! do
      if !s.bad.getD u true then
        s := s.fail u
        queue := queue.push u
    h := h + 1
  return s

/-- The surviving nodes, renumbered, with their old numbers. -/
def SharedState.compact (s : SharedState) : LocalGraph × Array Nat := Id.run do
  let mut newOf : Array Nat := Array.replicate s.rep.size 0
  let mut kept : Array Nat := #[]
  for u in [0:s.rep.size] do
    if !s.bad.getD u true then
      newOf := newOf.set! u kept.size
      kept := kept.push u
  let graph : LocalGraph := {
    rep := kept.map (s.rep[·]!)
    labels := kept.map (s.labels[·]!)
    labelList := kept.map (s.labelList[·]!)
    loops := kept.map (s.loops[·]!)
    out := kept.map fun u => (s.out[u]!).map fun e => match e.target with
      | .localNode w => { e with target := .localNode newOf[w]! }
      | .satNode _ => e }
  return (graph, kept)

/-- Let nodes that extend an individual's saturation node override it. A node overriding several
individuals is repeated once for each. Also returns the overridden saturation nodes. -/
def addOverrides (c : CoreTBox p) (sctx : CoupledSearchCtx) (graph : LocalGraph) (named : Nat → Bool) :
    LocalGraph × Std.HashSet Nat := Id.run do
  let mut graph := graph
  let mut overridden : Std.HashSet Nat := {}
  for i in [0:graph.rep.size] do
    if !named i then continue
    let ll := graph.labelList[i]!
    let mut first := true
    for j in ll do
      if let .atom (.nom _ true) := c.table.nodes.getD j .top then
        if let some r := sctx.st.nodeOf[j]? then
          if !overridden.contains r && sctx.ctx.stNomCanOverride.getD r false then
            let rLab := sctx.st.labels.getD r {}
            if ll.any (fun k => !rLab.contains k) then
              overridden := overridden.insert r
              let rRep := sctx.st.rep.getD r 0
              if first then
                first := false
                graph := { graph with
                  rep := graph.rep.set! i rRep
                  nomOverrides := graph.nomOverrides.push (r, i) }
              else
                graph := { graph with
                  nomOverrides := graph.nomOverrides.push (r, graph.rep.size)
                  rep := graph.rep.push rRep
                  labels := graph.labels.push graph.labels[i]!
                  labelList := graph.labelList.push ll
                  out := graph.out.push graph.out[i]!
                  loops := graph.loops.push graph.loops[i]! }
  return (graph, overridden)

/-- The saturation nodes that lean on overridden ones, transitively, and so are out of use. -/
def deactivatedBy (sctx : CoupledSearchCtx) (overrides : Array (Nat × Nat)) (overridden : Std.HashSet Nat) :
    Array Nat := Id.run do
  let mut deact : Array Nat := #[]
  let mut seen := overridden
  let mut queue := overrides.map (·.1)
  let mut h := 0
  while h < queue.size do
    let cur := queue[h]!
    h := h + 1
    for v in sctx.ctx.stNomUsers.getD cur #[] do
      if !seen.contains v then
        seen := seen.insert v
        deact := deact.push v
        queue := queue.push v
    for (_, v) in sctx.st.inn.getD cur #[] do
      if v != cur && sctx.satActive.getD v false && !seen.contains v then
        seen := seen.insert v
        deact := deact.push v
        queue := queue.push v
  return deact

/-- Drop the nodes that fail a check, and all that depend on them, and pack the rest. -/
def SharedState.finish (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) :
    Option LocalGraph := Id.run do
  let (s1, overrides) := (s0.checkData c sctx).checkNodes c sctx g
  let s := ((s1.agreeWithOverrides c sctx overrides).redirectToOverrides c sctx overrides).failBackwards
  let (graph, kept) := s.compact
  if kept.isEmpty then return none
  let (graph, overridden) := addOverrides c sctx graph fun i => s.hasNom.getD (kept.getD i 0) false
  return some { graph with nomDeact := deactivatedBy sctx graph.nomOverrides overridden }

end Sabrina.OWL2.SatGraph.Coupled
