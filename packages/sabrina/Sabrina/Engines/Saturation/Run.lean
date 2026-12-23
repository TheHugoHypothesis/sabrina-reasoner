import Sabrina.Engines.Saturation.Status

/-! Saturation of the named classes, alone or together with the individuals. -/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph.SatCheck

variable {p : Problem}

/-- Saturate the original named-class signature. Absent positive ids remain visible
    in the report without introducing new axioms into the normalized problem. -/
def run (c : CoreTBox p) (classes : List IRI) : Array (IRI × Option Nat) × Result :=
  let ix := c.index
  let named := classes.toArray.map fun a => (a, c.table.lookup (.lit a true))
  let paths := PathConsequences.build c ix
  let st := saturateWithPaths c ix paths (Relevance.build c ix) (named.filterMap (·.2))
  (named, statusWithPaths c ix paths st)

/-- Saturate the named classes together with the individuals, returning the derivation log
    for `SatCheck.checkSatLog`. Accepts a prebuilt `auto?` so callers can pass a certified
    `RoleAuto` without building it twice. -/
def runWithABoxLogged (c : CoreTBox p) (classes : List IRI) (abox : ABoxSeeds)
    (auto? : Option RoleAuto := none) :
    Array (IRI × Option Nat) × Result × ABoxStatus × Array SatStep := Id.run do
  let t := c.table
  let ix := c.index
  let named := classes.toArray.map fun a => (a, t.lookup (.lit a true))
  let paths := PathConsequences.buildWithAuto c ix auto?
  let nomIds := abox.individuals.map fun a => t.lookup (.nom a true)
  let mut missing := nomIds.any Option.isNone
  let mut extra : Array (Nat × Nat) := #[]
  for (a, cpt) in abox.labels do
    match t.lookup (.nom a true), t.lookup cpt with
    | some n, some l => extra := extra.push (n, l)
    | _, _ => missing := true
  let seeds := named.filterMap (·.2) ++ nomIds.filterMap id
  let (st, log) := saturateWithPathsLogged c ix paths (Relevance.build c ix) seeds extra
  let res := statusWithPaths c ix paths st
  let nodeOfInd := fun (a : Sabrina.OWL2.Individual) =>
    (t.lookup (.nom a true)).bind fun i => st.nodeOf[i]?
  let holdsNom := fun (v : Nat) (b : Sabrina.OWL2.Individual) =>
    match t.lookup (.nom b true) with
    | some j => (st.labels.getD v {}).contains j
    | none => false
  let mut inconsistent := false
  let mut incomplete := missing || !st.saturated
  let mut critReasons : Std.HashMap Nat Nat := {}
  for a in abox.individuals do
    match nodeOfInd a with
    | some v =>
      if st.clashed.getD v false then inconsistent := true
      if res.critical.getD v false then
        incomplete := true
        critReasons := critReasons.alter (res.directReason.getD v 99) (fun o => some (o.getD 0 + 1))
    | none => incomplete := true
  for (a, b) in p.diffInds do
    if (nodeOfInd a).any (holdsNom · b) then inconsistent := true
  if !p.negObjAssertions.isEmpty then
    let nomReps : Array Nat := st.nodeOf.fold (init := #[]) fun acc j u =>
      match t.nodes.getD j .top with
      | .atom (.nom _ true) => acc.push u
      | _ => acc
    for (r, a, b) in p.negObjAssertions do
      match nodeOfInd a, nodeOfInd b, t.lookupRole (r, false) with
      | some _, some _, some ρ =>
        let invρ := ix.inverse.getD ρ ρ
        for u in nomReps do
          if holdsNom u a then
            if (st.loops.getD u {}).contains ρ && holdsNom u b then
              inconsistent := true
            for edge in st.out.getD u #[] do
              if (ix.superRoles.getD edge.role #[]).contains ρ && holdsNom edge.target b then
                inconsistent := true
          if holdsNom u b then
            for edge in st.out.getD u #[] do
              if (ix.superRoles.getD edge.role #[]).contains invρ && holdsNom edge.target a then
                inconsistent := true
      | _, _, _ => incomplete := true
  -- Role chains can derive `r(a,b)` without an edge; keep such negative assertions open.
  if !p.chains.isEmpty && !p.negObjAssertions.isEmpty then incomplete := true
  return (named, res, { incomplete, inconsistent, criticalReasons := critReasons.toList }, log)

/-- Saturate the named classes together with the individuals (JAIR 2015, §3: individuals are
    nominal nodes in the same graph). -/
def runWithABox (c : CoreTBox p) (classes : List IRI) (abox : ABoxSeeds) :
    Array (IRI × Option Nat) × Result × ABoxStatus :=
  let auto? := if p.chains.isEmpty then none else buildCertifiedRoleAuto c c.index
  let (named, res, aboxSt, _) := runWithABoxLogged c classes abox auto?
  (named, res, aboxSt)

end Sabrina.OWL2.SatGraph
