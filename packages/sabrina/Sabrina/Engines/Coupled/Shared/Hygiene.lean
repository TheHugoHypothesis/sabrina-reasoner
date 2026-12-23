import Sabrina.Engines.Coupled.Shared.State
import Sabrina.Engines.Coupled.Shared.AtMost

/-! Checking the nodes of a finished shared model, so that only sound ones are kept. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Whether the named node `u` can keep a `≤ cnt r` label: all its `r`-edges count, whatever their
target, and an incoming one needs a named source that `u` points back to. -/
def SharedState.namedMaxOk (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (u cnt r : Nat) : Bool :=
  let over := fun (ρ : Nat) => (sctx.ix.superRoles.getD ρ #[]).contains r
  let selfCanon := (s.labelList[u]!).all fun jn =>
    match c.table.nodes.getD jn .top with
    | .atom (.nom _ true) =>
      match sctx.st.nodeOf[jn]? with
      | some v => s.satToLoc[v]? == some u
      | none => false
    | _ => true
  let incOk := (s.inn[u]!).all fun p =>
    s.bad.getD p.2 true || !over (sctx.ix.inverse.getD p.1 p.1) ||
    (selfCanon && s.hasNom.getD p.2 false &&
      (s.out[u]!).any fun e => over e.role && e.target == .localNode p.2)
  let loOk := (s.loops[u]!).fold (init := true) fun acc ρ => acc && !over ρ
  let outCnt := (s.out[u]!).foldl (init := 0) fun acc e => if over e.role then acc + e.count else acc
  incOk && loOk && outCnt ≤ cnt

/-- Whether an ABox model has already lost a critical individual. A `bad` node never recovers. Neither
does an individual whose `≤` label still fails after the at-mosts of the first round. -/
def SharedState.lostIndividual (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s : SharedState) : Bool :=
  g.allowCritNoms && (List.range g.critNodes.size).any fun u =>
    s.hasNom.getD u false && (s.bad.getD u false || (s.round > 0 && (s.labelList[u]!).any fun j =>
      match c.table.nodes.getD j .top with
      | .max cnt r _ => !s.namedMaxOk c sctx u cnt r
      | _ => false))

/-- Whether labels `u` and `w` have the same concepts. -/
def SharedState.sameLabel (s : SharedState) (u w : Nat) : Bool :=
  (s.labelList[u]!).all (s.labels[w]!).contains && (s.labelList[w]!).all (s.labels[u]!).contains

/-- Whether `u` has `cnt` distinct `ρ`-neighbours in `f`, as the kernel counts them. -/
def SharedState.minHolds (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SharedState) (u cnt ρ f : Nat) : Bool :=
  let t := c.table
  let edges := s.out[u]!
  let numSat := sctx.st.rep.size
  -- Named neighbours count once per individual, identified by the least active one in the label.
  let individual := fun (e : LocalEdge) => match e.target with
    | .localNode w =>
      ((s.labelList.getD w #[]).foldl (init := (none : Option Nat)) fun best k =>
        match t.nodes.getD k .top with
        | .atom (.nom _ true) =>
          match sctx.st.nodeOf[k]? with
          | some r =>
            if sctx.satActive.getD r false then some (match best with | some b => min b r | none => r)
            else best
          | none => best
        | _ => best).getD (numSat + w)
    | .satNode v => sctx.ctx.stCanonArr.getD v v
  let counts := fun (e : LocalEdge) =>
    s.targetAlive e.target && (sctx.ix.superRoles.getD e.role #[]).contains ρ && s.targetHas sctx e.target f
  (cnt == 1 && (s.loops[u]!).contains ρ && (s.labels[u]!).contains f) ||
  (cnt == 1 && edges.any counts) ||
  edges.any (fun e => e.role == ρ && e.filler == f && e.count ≥ cnt) ||
  (collectMinWitnesses [] (fun e => counts e && !s.targetNamed sctx e.target) edges.toList).foldl
      (fun acc e => acc + e.count) 0 +
    (collectMinNomWitnesses [] individual (fun e => counts e && s.targetNamed sctx e.target)
      edges.toList).length ≥ cnt

/-- Check `≤ cnt r.d` on `u`. When `u` is full, the nodes that point at it must refuse `d`. -/
def SharedState.checkMax (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState) (u cnt r d : Nat) :
    SharedState := Id.run do
  let mut s := s0
  let mc := s.countQualified sctx u r d
  if mc > cnt then return s.fail u
  if s.hasNom.getD u false then
    return if s.namedMaxOk c sctx u cnt r then s else s.fail u
  if mc == cnt then
    let invR := sctx.ix.inverse.getD r r
    for (rIn, w) in s.inn[u]! do
      if !s.bad.getD w true && (sctx.ix.superRoles.getD rIn #[]).contains invR then
        let lab := s.labels[w]!
        let refuses := !lab.contains d && match sctx.dualOf.getD d none with
          | some nd => lab.contains nd
          | none => false
        if !refuses then s := s.fail w
  return s

/-- Check nominal `j` on `u`, given the local node that overrides each saturation node of an individual so
far. The result is `none` if `u` fails, and `some (some r)` if `u` is to override `r`. -/
def SharedState.checkNominal (sctx : CoupledSearchCtx) (g : SharedCtx) (s : SharedState)
    (overrides : Std.HashMap Nat Nat) (u j : Nat) : Option (Option Nat) := Id.run do
  let lab := s.labels[u]!
  if (sctx.diffIndByNom.getD j #[]).any (fun (jb, _) => lab.contains jb) then return none
  let some r := sctx.st.nodeOf[j]? | return none
  if !sctx.satActive.getD r false then
    if !g.allowCritNoms then return none
    let some w := s.satToLoc[r]? | return none
    return if !s.bad.getD w true && (u == w || s.sameLabel u w) then some none else none
  if !(sctx.st.labelList.getD r #[]).all lab.contains then return none
  let rLab := sctx.st.labels.getD r {}
  if (s.labelList[u]!).all rLab.contains then return some none
  if !sctx.ctx.stNomCanOverride.getD r false then return none
  match overrides[r]? with
  | some w => return if w == u || s.sameLabel u w then some none else none
  | none => return some (some r)

/-- Check every label of every node, and mark the nodes that fail. Also returns the overrides of
`checkNominal`. -/
def SharedState.checkNodes (c : CoreTBox p) (sctx : CoupledSearchCtx) (g : SharedCtx) (s0 : SharedState) :
    SharedState × Std.HashMap Nat Nat := Id.run do
  let mut s := s0
  let mut overrides : Std.HashMap Nat Nat := {}
  let t := c.table
  for u in [0:s.rep.size] do
    if s.bad.getD u true then continue
    for j in s.labelList[u]! do
      match t.nodes.getD j .top with
      | .disj l r =>
        if !labeledAlternative t (s.labels[u]!) t.nodes.size l &&
            !labeledAlternative t (s.labels[u]!) t.nodes.size r then s := s.fail u; break
      | .some ρ f =>
        let holds := ((s.loops[u]!).contains ρ && (s.labels[u]!).contains f) ||
          (s.out[u]!).any fun e => (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
            s.targetAlive e.target && s.targetHas sctx e.target f
        if !holds then s := s.fail u; break
      | .min cnt ρ f =>
        if cnt ≥ 1 && !s.minHolds c sctx u cnt ρ f then s := s.fail u; break
      | .max cnt r d =>
        s := s.checkMax c sctx u cnt r d
        if s.bad.getD u true then break
      | .atom (.nom _ true) =>
        match s.checkNominal sctx g overrides u j with
        | some none => pure ()
        | some (some r) => overrides := overrides.insert r u
        | none => s := s.fail u; break
      | _ => pure ()
  return (s, overrides)

/-- Check the data ranges in the label of each node together. -/
def SharedState.checkData (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SharedState) : SharedState := Id.run do
  let mut s := s0
  for u in s.dataNodes do
    if u ≥ s.rep.size || s.bad.getD u true then continue
    let mut ds : List Concept := []
    for j in s.labelList[u]! do
      if sctx.isDataId.getD j false then ds := c.concept j :: ds
    if !ds.isEmpty then
      let csp := mkSubjectsDataCSP p [(0, ds)] []
      if !csp.isSROIQD || (solveDataCSP csp).isNone then s := s.fail u
  return s

end Sabrina.OWL2.SatGraph.Coupled
