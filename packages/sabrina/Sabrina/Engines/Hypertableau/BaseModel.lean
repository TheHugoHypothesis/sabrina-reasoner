import Sabrina.Engines.Hypertableau

/-! # E-HYP: base models

    A model of the critical ABox together with some premises, found by the hypertableau. Untrusted: the caller grafts it
    with `graftStateWithNodeOf` and certifies it with `certLocalCertCtx`. -/

namespace Sabrina.OWL2.Hypertableau

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Coupled

/-- Everything that the nodes `start` reach over active predecessors and users of individuals. -/
def usersOf (st : State) (crit : Array Bool) (ctx : LocalCertCtx) (start : Array Nat) : Std.HashSet Nat := Id.run do
  let mut seen : Std.HashSet Nat := start.foldl (·.insert ·) {}
  let mut work := start
  while !work.isEmpty do
    let v := work.back!
    work := work.pop
    for w in ctx.stNomUsers.getD v #[] ++ (st.inn.getD v #[]).map (·.2) do
      if !seen.contains w && !crit.getD w false && !st.clashed.getD w false then
        seen := seen.insert w
        work := work.push w
  return seen

/-- `g` as a base: every individual in it gets a node of its own that replaces the one in `st`, and what used those is
switched off. Also the individuals that would be lost with it. -/
def asBase (c : CoreTBox p) (st : State) (crit : Array Bool) (ctx : LocalCertCtx) (g0 : LocalGraph) :
    LocalGraph × Array Nat := Id.run do
  let isNom := fun (j : Nat) => match c.table.nodes.getD j .top with | .atom (.nom _ true) => true | _ => false
  let mut g := g0
  let mut replaced : Array Nat := #[]
  for u in [0:g0.rep.size] do
    for j in g0.labelList.getD u #[] do
      if isNom j then
        if let some r := st.nodeOf[j]? then
          if g.rep.getD u 0 == j then
            g := { g with nomOverrides := g.nomOverrides.push (r, u) }
          else
            g := { g with
              nomOverrides := g.nomOverrides.push (r, g.rep.size)
              rep := g.rep.push j
              labels := g.labels.push (g0.labels.getD u {})
              labelList := g.labelList.push (g0.labelList.getD u #[])
              out := g.out.push (g0.out.getD u #[])
              loops := g.loops.push (g0.loops.getD u {}) }
          replaced := replaced.push r
  let own : Std.HashSet Nat := replaced.foldl (·.insert ·) {}
  let off := (usersOf st crit ctx replaced).toArray.filter fun v => !own.contains v
  return ({ g with nomDeact := off }, (off.map (st.rep.getD · 0)).filter isNom)

/-- What the hypertableau found out about `premises` together with all individuals. -/
inductive WholeOutcome where
  /-- A base model, and for each list of premises its node that has them. -/
  | model (g : LocalGraph) (nodes : Array Nat)
  | refuted (pf : IntRefute)
  | unknown

/-- Decide `premises` together with the critical ABox, whose individuals are `roots`. Those that the new nodes would
switch off join the roots of the next round. A model also has an element with each of `others`. Untrusted. -/
def HypFallback.decideWhole (hf : HypFallback) (c : CoreTBox p) (st : State) (crit : Array Bool) (ctx : LocalCertCtx)
    (roots : Array Nat) (work : Nat) (premises : Array Nat) (others : Array (Array Nat)) : Nat → WholeOutcome
  | 0 => .unknown
  | fuel + 1 =>
    -- The search takes at least a step for each individual, and a step costs as much work as there are nodes. The
    -- translation into clauses takes about a step for each concept.
    if max c.table.nodes.size (roots.size * roots.size) > work then .unknown else
    let result := Observability.timed "coupled.hyp_whole" (fun _ => runHypBase c hf.cb.get st crit ctx premises others roots { maxWork := work })
      (fun r => [("premises", .nat premises.size), ("others", .nat others.size), ("roots", .nat roots.size),
        ("res", .str (match r with | .openGraph _ | .rejectedGraph .. => "model" | .closed .. => "closed" | .unknown why .. => why))])
    match result with
    | .openGraph g =>
      let (g, lost) := asBase c st crit ctx g
      if !lost.isEmpty then hf.decideWhole c st crit ctx (roots ++ lost) work premises others fuel
      else
        let nodes := (#[premises] ++ others).filterMap fun ks =>
          (List.range g.rep.size).find? fun u => ks.all (g.labels.getD u {}).contains
        if nodes.size == others.size + 1 then .model g nodes else .unknown
    | .closed pf _ => if others.isEmpty then .refuted (pf.toIntRefute (.ofList [(0, 0)]) 1) else .unknown
    | _ => .unknown

end Sabrina.OWL2.Hypertableau
