import Sabrina.Engines.Coupled.Step.Forced
import Sabrina.Engines.Coupled.Step.Disjunction
import Sabrina.Engines.Coupled.Step.AtMost
import Sabrina.Engines.Coupled.Step.Exists
import Sabrina.Engines.Coupled.Step.Antecedent
import Sabrina.Engines.Coupled.Step.Finish
import Sabrina.Observability.Task
import Sabrina.Observability.MemoryBudget

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- The phases of a search step that work on nodes, in priority order, for the nodes below `gHi`; `m` nodes in all.
Node order (`sctx.nodeFirst`): every priority on one node before the next, newest node
first, so a conflict under one individual backtracks over that individual's choices first
instead of over every other individual's. Otherwise each priority over all nodes. A node without
a dirty bit does nothing in any priority, so only dirty nodes are visited (`prevDirtyAny`).
A function and not a loop: a loop that returns early keeps its state for the result, and then the phases copy the
arrays that they write to. -/
private def runPhases (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache) (search : SearchFn)
    (inPlace allowGraft existBeforeDisj fastCommit deferChains : Bool) (repairFuel m : Nat) :
    Nat → Nat → SatState → Nat → Phase
  | 0, _, s, rem => .next s rem
  | nodes + 1, gHi, s, rem =>
    let lo := if sctx.nodeFirst then s.prevDirtyAny gHi else 0
    if sctx.nodeFirst && lo ≥ gHi then .next s rem else
    let hi := if sctx.nodeFirst then lo + 1 else m
    let disjFirst :=
      if existBeforeDisj then .next s rem
      else branchDisjunctions c sctx cache search deferChains lo hi s repairFuel rem
    disjFirst.andThen fun s rem =>
    (enforceAtMosts c sctx search deferChains lo hi s repairFuel rem).andThen fun s rem =>
    (witnessExistentials c sctx cache search inPlace allowGraft existBeforeDisj deferChains lo hi s
      repairFuel rem).andThen fun s rem =>
    (if existBeforeDisj then
      branchFewestDisjuncts c sctx cache search fastCommit lo hi s repairFuel rem
    else .next s rem).andThen fun s rem =>
    (refuteAntecedents c sctx search allowGraft deferChains fastCommit lo hi s repairFuel rem).andThen fun s rem =>
      runPhases c sctx cache search inPlace allowGraft existBeforeDisj fastCommit deferChains repairFuel m nodes lo s rem

/-- All labels that the search added on the way to `s`. -/
private def labelsMade (s : SatState) : Nat := s.qProcessed + s.labelQueue.size

/-- The budget `rem` after paying for the labels of the step that led to `s`, with `made` labels before it. The number
is passed along because reading it from the state before the step keeps that state, and then the step copies every
array that it writes to (`ore_ont_15846`). -/
private def payLabels (sctx : CoupledSearchCtx) (made : Nat) (s : SatState) (rem : Nat) : Nat :=
  if sctx.labelsPerCall == 0 then rem else rem - (labelsMade s - made) / sctx.labelsPerCall

/-- One step of `searchSatAux`: a result, or a tail call to continue with. Propagates, then runs the
phases in priority order; the first one that acts ends the step. With `inPlace`, a witness that clashes
gives `.retry` instead of the next alternative. `search` explores the alternatives of a choice. -/
def searchSatStep (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache) (search : SearchFn)
    (inPlace allowGraft : Bool) (budget : Nat) (s0 : SatState) (repairFuel : Nat) :
    SatStepRes × Nat := Id.run do
  if budget == 0 || Observability.abandoned budget || Observability.outOfRoom budget then return (.incomplete, 0)
  let mut rem := budget - 1
  let deferChains := !sctx.critNomRoot.isEmpty
  let mut s := (s0.propagate c sctx (!deferChains)).capChainLogs.advanceDirty
  if s.clashed then return (.clashed, rem)
  let m := s.rep.size
  -- With chains, minimal witnessing and no critical nominals, existentials come before disjunctions:
  -- their consequences settle many disjuncts that would otherwise be guessed and undone.
  let existBeforeDisj :=
    allowGraft && sctx.minShortfall && sctx.critNomRoot.isEmpty && sctx.ctx.auto?.isSome
  let fastCommit := existBeforeDisj && sctx.reuseMode > 0
  let start := (forcedAntecedents c sctx s repairFuel rem).andThen fun s rem =>
    if existBeforeDisj && !sctx.nodeFirst then
      eagerExists c sctx cache allowGraft s deferChains repairFuel rem
    else .next s rem
  match start with
  | .done r => return r
  | .next s' rem' => s := s'; rem := rem'
  match runPhases c sctx cache search inPlace allowGraft existBeforeDisj fastCommit deferChains repairFuel m
      (if sctx.nodeFirst then m else 1) m s rem with
  | .done r => return r
  | .next s' rem' => s := s'; rem := rem'
  -- Flush any deferred chain propagation before finalizing or `checkLocalModel`.
  if deferChains && s.chainDirty then
    match flushChains c sctx s repairFuel rem with
    | .done r => return r
    | .next s' _ => s := s'
  -- Critical-ABox search: close `∃r.f` labels along edges; if any were added, keep searching.
  if !sctx.critNomRoot.isEmpty then
    let (sC, added) := s.closeExistLabels c sctx
    if added then
      let sC := sC.propagate c sctx true
      if sC.clashed then return (.clashed, rem)
      return (.tail sC repairFuel, rem)
    return (.satCrit s, rem)
  return finishGraph c sctx search s repairFuel rem

/-! ### Many choices, few states

An alternative of a choice may be explored by a nested call, while the caller keeps the state before the choice. That
is quick, but the state after the choice then copies every array that it writes to, and a large ABox makes thousands of
choices, one inside the other: at 1 MB for each of 6,000 (`mowlcorp GRO`), that is all the memory there is.

`searchWithBackups` keeps few of them. It runs one step after the other, and a step that makes a choice says which state
to explore next and ends (`SatRawRes.explore`). When that comes to a clash, the search goes back to the last backup
before the choice and runs the steps since then again, with what is known about their alternatives (`ChoiceLog`): every
step gives the same result again, so the search is the same. The backups lie closer together near the present step, where
most choices are taken back: to undo `d` steps takes about `d` steps again, and there are only about `log n` backups
for `n` steps. -/

/-- What a step needs to run again as it did before. -/
structure ChoiceLog where
  /-- The budget at its start. Every step spends some, so this tells the steps apart. -/
  budget : Nat
  /-- The alternatives explored so far: the budget given, whether it clashed, and the budget left. -/
  tried : List (Nat × Bool × Nat) := []
  /-- The budget given to the alternative that is being explored, if the step has to run again after it. -/
  open? : Option Nat := none
  /-- It works in place (`searchSatStep`). -/
  inPlace : Bool := true

/-- The start of a step. -/
structure SearchPoint where
  sctx : CoupledSearchCtx
  s : SatState
  budget : Nat
  fuel : Nat
  /-- `labelsMade s`, see `payLabels`. -/
  made : Nat
  /-- The number of steps before this one. -/
  steps : Nat

/-- A point to go back to, and the choices from there to the next backup. -/
structure Backup where
  point : SearchPoint
  log : Array ChoiceLog := #[]

/-- Drop the backups (newest first) that are close to others for how far back they are: the steps between two that stay
are no more than the steps from the newer one to step `now`, or they were so far apart already. -/
partial def thinBackups (now : Nat) : List Backup → List Backup
  | a :: b :: c :: rest =>
    if a.point.steps - c.point.steps ≤ now - a.point.steps then
      thinBackups now (a :: { c with log := c.log ++ b.log } :: rest)
    else a :: thinBackups now (b :: c :: rest)
  | few => few

/-- Go back to the last choice with alternatives left, whose present one came out as `(clashed, left)`: the backups
that stay, and the choices from the last of them to that one, which run again. -/
def lastOpenChoice (clashed : Bool) (left : Nat) : List Backup → Option (List Backup × List ChoiceLog)
  | [] => none
  | b :: rest => Id.run do
    for k in [0:b.log.size] do
      let i := b.log.size - 1 - k
      if let some entry := b.log[i]? then
        if let some given := entry.open? then
          let entry := { entry with tried := (given, clashed, left) :: entry.tried, open? := none }
          return some ({ b with log := #[] } :: rest, (b.log.extract 0 i).toList ++ [entry])
    return lastOpenChoice clashed left rest

/-- The search from `pt` on, step by step. `again` are the choices ahead that were made before; `since` steps ago there
was a backup, and the next is due after `len`: twice as many as before if none failed in the meantime, half as many
after a failure, but for a large state so many that they cost about as much as the backup. -/
partial def searchWithBackups (c : CoreTBox p) (cache : CoupledSubGraphCache) (allowGraft : Bool)
    (backups : List Backup) (again : List ChoiceLog) (pt : SearchPoint) (since len : Nat) : SatRawRes × Nat :=
  if since ≥ len then
    searchWithBackups c cache allowGraft (thinBackups pt.steps ({ point := pt } :: backups)) again pt 0 (len * 2)
  else
    let { sctx, s, budget, fuel, made, steps } := pt
    let (log, again) := match again with
      | entry :: rest => if entry.budget == budget then (entry, rest) else ({ budget }, again)
      | [] => ({ budget }, [])
    let search : SearchFn := fun sctx rem s fuel => match log.tried.lookup rem with
      | some (clashed, left) => (if clashed then .clashed else .incomplete, left)
      | none => (.explore sctx s fuel, rem)
    let record := fun (log : ChoiceLog) => match backups with
      | b :: rest => { b with log := b.log.push log } :: rest
      | [] => []
    let recordIfNeeded := fun (_ : Unit) => if log.tried.isEmpty && log.inPlace then backups else record log
    let goBack := fun (to : Option (List Backup × List ChoiceLog)) (final : SatRawRes × Nat) => match to with
      | some (b :: rest, again) =>
        searchWithBackups c cache allowGraft (b :: rest) again b.point 0
          (max (1 + b.point.s.rep.size / 1024) (len / 2))
      | _ => final
    match searchSatStep c sctx cache search (log.inPlace && s.rep.size ≥ 1024) allowGraft budget s fuel with
    | (.tail s fuel, rem) =>
      let made' := labelsMade s
      let budget := payLabels sctx made s rem
      searchWithBackups c cache allowGraft (recordIfNeeded ()) again
        { sctx, s, budget, fuel, made := made', steps := steps + 1 } (since + 1) len
    | (.last s fuel, rem) =>
      let made := labelsMade s
      searchWithBackups c cache allowGraft (recordIfNeeded ()) again
        { sctx, s, budget := rem, fuel, made, steps := steps + 1 } (since + 1) len
    | (.explore sctx s fuel, rem) =>
      let made := labelsMade s
      searchWithBackups c cache allowGraft (record { log with open? := some rem }) again
        { sctx, s, budget := rem, fuel, made, steps := steps + 1 } (since + 1) len
    | (.sat g, rem) => (.sat g, rem)
    | (.satCrit s, rem) => (.satCrit s, rem)
    | (.clashed, rem) => goBack (lastOpenChoice true rem backups) (.clashed, rem)
    -- Without budget no choice before it does better.
    | (.incomplete, 0) => (.incomplete, 0)
    | (.incomplete, rem) => goBack (lastOpenChoice false rem backups) (.incomplete, rem)
    | (.retry, rem) => match backups with
      | b :: rest =>
        goBack (some ({ b with log := #[] } :: rest, b.log.toList ++ [{ log with inPlace := false }])) (.incomplete, rem)
      | [] => (.incomplete, rem)

/-- How many choices, and how many node copies across open choices, keep a state each before `searchWithBackups` takes
over. Neither is a limit: the search is the same. -/
def nestedChoices : Nat := 512
def nestedNodeBudget : Nat := 131072

/-- Internal loop returning the raw result so critical-ABox `.satCrit s` propagates out of
    every recursive branching call without converting through `LocalGraph`. The first nested choices, up to
    `nestedChoices` and `nestedNodeBudget` node copies, are nested calls; further ones, those of a large state, and all
    when memory gets tight are not. In a large state the steps work in place (`ore_ont_15846`: 600,000 steps, 110,000
    nodes). -/
partial def searchSatAuxRaw (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache)
    (allowGraft : Bool) (budget : Nat) (s0 : SatState) (repairFuel made depth : Nat) : SatRawRes × Nat :=
  if s0.rep.size ≥ 1024 || depth ≥ nestedChoices || depth * s0.rep.size ≥ nestedNodeBudget then
    searchWithBackups c cache allowGraft [] [] { sctx, s := s0, budget, fuel := repairFuel, made, steps := 0 } 4 4
  else
    let search : SearchFn := fun sctx rem s fuel => searchSatAuxRaw c sctx cache allowGraft rem s fuel (labelsMade s)
      (if Observability.memoryTight rem then nestedChoices else depth + 1)
    match searchSatStep c sctx cache search false allowGraft budget s0 repairFuel with
    | (.tail s fuel, rem) =>
      searchSatAuxRaw c sctx cache allowGraft (payLabels sctx made s rem) s fuel (labelsMade s) depth
    | (.last s fuel, rem) => searchSatAuxRaw c sctx cache allowGraft rem s fuel (labelsMade s) depth
    | (.sat g, rem) => (.sat g, rem)
    | (.satCrit s, rem) => (.satCrit s, rem)
    | (.clashed, rem) => (.clashed, rem)
    | (.incomplete, rem) | (.explore .., rem) | (.retry, rem) => (.incomplete, rem)

/-- Find the next unsatisfied obligation in `SatState` and branch/expand with a global step budget. -/
def searchSatAux (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache)
    (allowGraft : Bool) (budget : Nat) (s0 : SatState) (repairFuel : Nat) : SatSearchRes × Nat :=
  match searchSatAuxRaw c sctx cache allowGraft budget s0 repairFuel (labelsMade s0) 0 with
  | (.sat g, rem) => (.sat g, rem)
  | (.satCrit s, rem) => (.sat (dedupNomEdges c sctx s.toLocalGraph), rem)
  | (.clashed, rem) => (.clashed, rem)
  | (.incomplete, rem) | (.explore .., rem) => (.incomplete, rem)

/-- Variant of `searchSatAux` for `buildCritABoxModel` that returns the live `SatState`. -/
def searchSatAuxCrit (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache)
    (allowGraft : Bool) (budget : Nat) (s0 : SatState) (repairFuel : Nat) : SatCritRes × Nat :=
  match searchSatAuxRaw c sctx cache allowGraft budget s0 repairFuel (labelsMade s0) 0 with
  | (.satCrit s, rem) => (.sat s, rem)
  | (.sat _, rem) => (.incomplete, rem)
  | (.clashed, rem) => (.clashed, rem)
  | (.incomplete, rem) | (.explore .., rem) => (.incomplete, rem)

/-- One search attempt at a fixed budget / local-node cap, returning the winning/last `reuseMode`. -/
private def searchSatCoupledOnceMode (c : CoreTBox p) (sctx : CoupledSearchCtx) (premises : Array Nat)
    (cache : CoupledSubGraphCache) (budget : Nat) : SatSearchRes × Nat := Id.run do
  if premises.isEmpty then return (.incomplete, sctx.reuseMode)
  let (u0, s0) := SatState.empty.allocNode c sctx premises[0]!
  let mut s := s0
  for k in premises do
    s := s.addLabel c sctx u0 k
  -- If deterministic propagation of the premises already clashes, no retry with different
  -- `reuseMode`, `allowGraft`, or `minShortfall` can succeed.
  s := s.propagate c sctx true
  if s.clashed then return (.clashed, sctx.reuseMode)
  let hasChainVis := sctx.critNomRoot.isEmpty && sctx.ctx.auto?.isSome
  let (res1, _) := searchSatAux c sctx cache true budget s 2
  match res1 with
  | .sat g => return (.sat g, sctx.reuseMode)
  | .incomplete =>
    -- When `allowGraft = true` hit `maxLocalNodes` or `budget` in chain fast-path mode,
    -- disabling grafting only creates *more* local nodes; return `.incomplete` so
    -- `searchSatCoupled` immediately escalates `maxLocalNodes` / `budget`.
    if hasChainVis && sctx.reuseMode > 0 then return (.incomplete, sctx.reuseMode)
    let (res2, _) := searchSatAux c sctx cache false (min budget 800) s 2
    match res2 with
    | .sat g => return (.sat g, sctx.reuseMode)
    | _ =>
      if !sctx.minShortfall || !sctx.hasMultiMin then return (res2, sctx.reuseMode)
      let (res3, _) := searchSatAux c { sctx with minShortfall := false } cache true budget s 2
      match res3 with
      | .sat g => return (.sat g, sctx.reuseMode)
      | _ => return (res2, sctx.reuseMode)
  | .clashed =>
    if hasChainVis && sctx.reuseMode > 0 then
      let (res1c, _) := searchSatAux c { sctx with reuseMode := 0 } {} true budget s 2
      match res1c with
      | .sat g => return (.sat g, 0)
      | .incomplete =>
        if sctx.reuseMode ≥ 2 then
          let (res1b, _) := searchSatAux c { sctx with reuseMode := 1 } {} true budget s 2
          match res1b with
          | .sat g => return (.sat g, 1)
          | .incomplete => return (.incomplete, 1)
          | .clashed => return (.incomplete, 0)
        else return (.incomplete, 0)
      | .clashed => pure ()
    let (res2, _) := searchSatAux c { sctx with reuseMode := 0 } {} false (min budget 800) s 2
    match res2 with
    | .sat g => return (.sat g, 0)
    | _ =>
      if !sctx.minShortfall || !sctx.hasMultiMin then return (res2, 0)
      let (res3, _) := searchSatAux c { sctx with reuseMode := 0, minShortfall := false } cache true budget s 2
      match res3 with
      | .sat g => return (.sat g, 0)
      | _ => return (res2, 0)

/-- One search attempt at a fixed budget / local-node cap. -/
def searchSatCoupledOnce (c : CoreTBox p) (sctx : CoupledSearchCtx) (premises : Array Nat)
    (cache : CoupledSubGraphCache) (budget : Nat) : SatSearchRes :=
  (searchSatCoupledOnceMode c sctx premises cache budget).1

/-- Run fast local completion-graph search for `premises`. Instead of a fixed ontology-tuned budget,
    an `.incomplete` outcome escalates geometrically (budget ×4, local-node cap ×2) for up to
    `levels` extra attempts, so hard queries get more room and easy ones stay cheap. The last attempt
    has room for a model as large as its budget allows: a long succession of witnesses needs few steps
    for each node, and the per-class tableau that follows a failure is far slower on it. After it comes a
    search without reuse of nodes; `noReuse` is its budget if not that of the last attempt, 0 for none. -/
def searchSatCoupled (c : CoreTBox p) (sctx : CoupledSearchCtx) (premises : Array Nat)
    (cache : CoupledSubGraphCache := {}) (budget : Nat := 1500) (levels : Nat := 2)
    (noReuse : Option Nat := none) : SatSearchRes :=
  match searchSatCoupledOnceMode c sctx premises cache budget, levels with
  | (.incomplete, nextMode), levels' + 1 =>
    let nextCache := if nextMode ≥ 2 then cache else {}
    let cap := if levels' == 0 then max (sctx.maxLocalNodes * 2) (budget * 4) else sctx.maxLocalNodes * 2
    searchSatCoupled c { sctx with maxLocalNodes := cap, reuseMode := nextMode }
      premises nextCache (budget * 4) levels' noReuse
  | (.incomplete, nextMode), 0 =>
    let last := noReuse.getD budget
    if last > 0 && nextMode > 0 && sctx.critNomRoot.isEmpty && sctx.ctx.auto?.isSome then
      (searchSatCoupledOnceMode c { sctx with reuseMode := 0 } premises {} last).1
    else .incomplete
  | (res, _), _ => res

/-- Critical-ABox model search. Roots `R`: every critical, non-clashed saturation node of a
    positive nominal, plus every active nominal node the model must change. `D`: the backward
    closure of `R` over active predecessors and nominal users; nominal nodes in `D` join `R`. Each
    root becomes a local node initialised with its saturation label, `searchSatAux` completes the
    graph without grafting onto `D`, and active nominal nodes whose local copies gained labels join
    `R` for the next round. The result overrides `R` and deactivates `D \ R`. Untrusted: the caller
    grafts it with `graftStateWithNodeOf` and certifies it with `certLocalCertCtx`. -/
def buildCritABoxModel (c : CoreTBox p) (sctx0 : CoupledSearchCtx) (budget : Nat := 200000)
    (levels : Nat := 2) (extraPremises : Array Nat := #[]) (seedRoots : Array Nat := #[])
    (extraRoots : Array (Array Nat) := #[]) :
    Option LocalGraph := Id.run do
  let t := c.table
  let n := sctx0.st.rep.size
  let isNomNode (r : Nat) : Bool :=
    match t.nodes.getD (sctx0.st.rep.getD r 0) .top with
    | .atom (.nom _ true) => sctx0.st.nodeOf[sctx0.st.rep.getD r 0]? == some r
    | _ => false
  let mut roots : Array Nat := #[]
  let mut inR : Std.HashSet Nat := {}
  for r in [0:n] do
    if sctx0.crit.getD r false && !sctx0.st.clashed.getD r false && isNomNode r then
      roots := roots.push r; inR := inR.insert r
  for r in seedRoots do
    if r < n && !inR.contains r && !sctx0.st.clashed.getD r false && isNomNode r then
      roots := roots.push r; inR := inR.insert r
  if roots.isEmpty then return none
  let mut maxNodes := roots.size + 4096
  -- Start at `budget / 64` per variant and escalate ×4 per level up to `budget` (`levels + 1`,
  -- 4 levels total: `budget/64`, `budget/16`, `budget/4`, `budget`). Total work across all 4
  -- variants stays well below the old single-variant 3-level schedule (`21 * budget`).
  -- Many roots need a larger first level: below ~24 steps per root every variant ends
  -- `incomplete` (FPSO-BS: 519 roots, 4 wasted variants at 3125). The per-root floor is not
  -- capped by `budget`: `ore_ont_16315` (43 497 roots) needs about 5 steps per root, more than
  -- `budget`, and spent all four variants at the cap first.
  let mut bud := max (min budget (max 1000 (budget / 64))) (roots.size * 24)
  let levels := levels + 1
  let mut lvl := 0
  let variants : Array (Bool × Bool) := #[(true, false), (true, true), (false, false), (false, true)]
  let mut dead : Array Bool := Array.replicate variants.size false
  let mut distDead : Bool := false
  let seedCritNomEdges := fun (sctxV : CoupledSearchCtx) (s0 : SatState) => Id.run do
    -- Critical-ABox search defers chain passes until after search (`searchSatStep`).
    let mut s := s0.propagate c sctxV false
    if s.clashed then return s
    let m := s.rep.size
    let mut changed := true
    let mut iter := 0
    while changed && !s.clashed && iter < 8 do
      changed := false
      iter := iter + 1
      for u in [0:m] do
        for j in s.oblList[u]! do
          let rf? : Option (Nat × Nat) := match t.nodes.getD j .top with
            | .some ρ f => some (ρ, f)
            | .min 1 ρ f => some (ρ, f)
            | _ => none
          if let some (ρ, f) := rf? then
            if let .atom (.nom _ true) := t.nodes.getD f .top then
              if let some r := sctxV.st.nodeOf[f]? then
                if let some uR := sctxV.critNomRoot[r]? then
                  if uR < m && !(s.out[u]!).any (fun e => e.role == ρ && e.target == .localNode uR) then
                    let existingGrp? := (s.out[u]!).findSome? fun e =>
                      if e.target == .localNode uR then some e.group else none
                    s := s.addEdge c sctxV u ρ f 1 (.localNode uR) existingGrp?
                    changed := true
                    if s.clashed then return s
      for u in [0:m] do
        if !s.hasNom.getD u false || s.inn[u]!.isEmpty then continue
        for j in s.oblList[u]! do
          if let .max cnt sRole _ := t.nodes.getD j .top then
            if cnt ≥ 1 then
              for (rIn, pSrc) in s.inn[u]! do
                let invRIn := sctxV.ix.inverse.getD rIn rIn
                if pSrc != u && s.hasNom.getD pSrc false &&
                    (sctxV.ix.superRoles.getD invRIn #[]).contains sRole &&
                    !(s.out[u]!).any (fun e => (sctxV.ix.superRoles.getD e.role #[]).contains sRole &&
                      e.target == .localNode pSrc) then
                  let existingGrp? := (s.out[u]!).findSome? fun e =>
                    if e.target == .localNode pSrc then some e.group else none
                  s := s.addEdge c sctxV u invRIn (s.rep.getD pSrc 0) 1 (.localNode pSrc) existingGrp?
                  changed := true
                  if s.clashed then return s
      if changed then
        s := s.propagate c sctxV false
    return s
  let initRootNode := fun (sctxV : CoupledSearchCtx) (s0 : SatState) (r : Nat) => Id.run do
    let (u, s1) := s0.allocNode c sctxV (sctxV.st.rep.getD r 0)
    let mut s2 := s1
    for k in sctxV.st.labelList.getD r #[] do
      s2 := s2.addLabel c sctxV u k
    for ρ in sctxV.st.loops.getD r {} do
      s2 := s2.addLoop sctxV u ρ
    if r < sctxV.origNodeCount then
      if let some opn := sctxV.satTransferOpen.getD r none then
        let mut tr := s2.transferred[u]!
        for k in sctxV.st.labelList.getD r #[] do
          if !opn.contains k then tr := tr.insert k
        s2 := { s2 with transferred := s2.transferred.set! u tr }
    return (u, s2)
  let buildFreshInitState := fun (sctxV : CoupledSearchCtx) (rs : Array Nat) => Id.run do
    let mut s0 := SatState.empty
    let mut rLoc : Array Nat := Array.mkEmpty rs.size
    for r in rs do
      let (u, s1) := initRootNode sctxV s0 r
      rLoc := rLoc.push u
      s0 := s1
    if !extraPremises.isEmpty then
      let (uE, s1) := s0.allocNode c sctxV extraPremises[0]!
      s0 := s1
      for k in extraPremises do
        s0 := s0.addLabel c sctxV uE k
    for ep in extraRoots do
      if !ep.isEmpty then
        let (uE, s1) := s0.allocNode c sctxV ep[0]!
        s0 := s1
        for k in ep do
          s0 := s0.addLabel c sctxV uE k
    return (s0, rLoc)
  let stateHitsNewBan := fun (st : SatState) (newBan : Array Nat) => Id.run do
    if newBan.isEmpty then return false
    let mut nb : Std.HashSet Nat := {}
    for v in newBan do
      nb := nb.insert v
    for u in [0:st.rep.size] do
      for e in st.out[u]! do
        if let .satNode v := e.target then
          if nb.contains v then return true
    return false
  let mut rootsDirty : Bool := true
  let mut prevRootCount : Nat := 0
  let mut sDistRootCount : Nat := 0
  let mut ban : Std.HashSet Nat := {}
  let mut pendingSDistBan : Array Nat := #[]
  let mut critNomRoot : Std.HashMap Nat Nat := {}
  let mut rootLocal : Array Nat := #[]
  let mut sctx : CoupledSearchCtx := sctx0
  let mut sDist : SatState := SatState.empty
  let mut sDistValid : Bool := false
  let mut sAllowInit? : Option SatState := none
  let mut prevWin? : Option (SatState × Bool × Bool × Std.HashMap Nat Nat × Array Nat) := none
  let mut lastSDistCtx : CoupledSearchCtx := sctx0
  let collectGrown := fun (sFin : SatState) (rs : Array Nat) (inR0 : Std.HashSet Nat) => Id.run do
    let mut rs := rs
    let mut inR := inR0
    let mut grown := false
    for u in [0:sFin.rep.size] do
      if (sFin.mergedInto.getD u none).isSome then continue
      let ll := sFin.labelList.getD u #[]
      for j in ll do
        if let .atom (.nom _ true) := t.nodes.getD j .top then
          if let some r := sctx0.st.nodeOf[j]? then
            if !inR.contains r && sctx0.satActive.getD r false &&
                ll.any (fun k => !(sctx0.st.labels.getD r {}).contains k) then
              rs := rs.push r; inR := inR.insert r; grown := true
    return (rs, inR, grown)
  let finalizeSat := fun (sFin : SatState) (rs : Array Nat) (rLoc : Array Nat) (banSet : Std.HashSet Nat) (inRSet : Std.HashSet Nat) (ctxFin : CoupledSearchCtx) =>
    let g := dedupNomEdges c ctxFin sFin.toLocalGraph
    Id.run do
      let mut nomToLocal : Std.HashMap Nat Nat := {}
      for u in [0:g.rep.size] do
        for j in g.labelList.getD u #[] do
          if let .atom (.nom _ true) := t.nodes.getD j .top then
            if !nomToLocal.contains j then
              nomToLocal := nomToLocal.insert j u
      let mut rep := g.rep
      let mut labels := g.labels
      let mut labelList := g.labelList
      let mut out := g.out
      let mut loops := g.loops
      let mut nomOverrides : Array (Nat × Nat) := #[]
      for i in [0:rs.size] do
        let repJ := sctx0.st.rep.getD rs[i]! 0
        let uFallback := rLoc.getD i i
        let uLoc := nomToLocal.getD repJ uFallback
        if rep.getD uLoc 0 == repJ then
          if sctx0.satActive.getD rs[i]! false || uLoc != uFallback || g.rep.size < rs.size then
            nomOverrides := nomOverrides.push (rs[i]!, uLoc)
        else
          -- `rs[i]` was merged into `uLoc` (which carries another nominal as its `rep`):
          -- emit a twin node `uTwin > uLoc` with `rep := repJ` and zero incoming edges so
          -- `nodeOfWf` (`st.rep[nodeOf[k]] == k`) and `nomCoLe` (`nomCanon uLoc == uLoc`) hold.
          let uTwin := rep.size
          rep := rep.push repJ
          labels := labels.push (labels.getD uLoc {})
          labelList := labelList.push (labelList.getD uLoc #[])
          out := out.push (out.getD uLoc #[])
          loops := loops.push (loops.getD uLoc {})
          nomOverrides := nomOverrides.push (rs[i]!, uTwin)
      let nomDeact := banSet.toArray.filter fun v => !inRSet.contains v
      return ({ rep, labels, labelList, out, loops, nomOverrides, nomDeact } : LocalGraph)
  while true do
    let mut winRes? : Option (SatState × Bool × Bool × Std.HashMap Nat Nat × Array Nat) := none
    if rootsDirty then
      -- Incremental `D`: backward closure from only the newly added roots; reached nominal nodes
      -- join `roots` and are closed in the same queue.
      let mut newBan : Array Nat := #[]
      let mut q : Array Nat := #[]
      for i in [prevRootCount:roots.size] do
        let r := roots[i]!
        if sctx0.satActive.getD r false && !ban.contains r then
          ban := ban.insert r; newBan := newBan.push r; q := q.push r
      let mut h := 0
      while h < q.size do
        let cur := q[h]!
        h := h + 1
        let users := sctx0.ctx.stNomUsers.getD cur #[]
        let preds := (sctx0.st.inn.getD cur #[]).map (·.2)
        for v in users ++ preds do
          if v != cur && sctx0.satActive.getD v false && !ban.contains v then
            ban := ban.insert v; newBan := newBan.push v; q := q.push v
            if isNomNode v && !inR.contains v then
              roots := roots.push v; inR := inR.insert v
      for v in newBan do
        pendingSDistBan := pendingSDistBan.push v
      -- Fast path: warm-start directly from the previous round's completed `SatState` if no edge
      -- targets a newly banned saturation node. Falls back to `sDist` on any clash or incomplete.
      let mut warmHit? : Option (SatState × Bool × Bool × Std.HashMap Nat Nat × Array Nat) := none
      if let some (sWin, wDist, wNf, wCritNom, wRootLoc) := prevWin? then
        prevWin? := none
        if !stateHitsNewBan sWin newBan then
          let addedRoots := roots.size - prevRootCount
          let (sW, wCrit', wLoc', newAlloc, warmOk) := Observability.timed "coupled.crit_abox.warm_s" (fun _ => Id.run do
            let mut st := sWin
            let mut wc := wCritNom
            let mut wl := wRootLoc
            let mut nAlloc := 0
            let wCtx0 : CoupledSearchCtx := { sctx0 with
              critNomRoot := wc, graftBan := ban, distinctNoms := wDist, nodeFirst := wNf,
              maxLocalNodes := max maxNodes (roots.size + 4096) }
            for i in [prevRootCount:roots.size] do
              let r := roots[i]!
              let repJ := sctx0.st.rep.getD r 0
              let existing? := (st.nomNodes.getD repJ #[]).find? fun u =>
                u < st.rep.size && (st.mergedInto.getD u none).isNone
              match existing? with
              | some u0 =>
                let u := st.findRoot u0
                wc := wc.insert r u
                wl := wl.push u
                for k in sctx0.st.labelList.getD r #[] do
                  st := st.addLabel c wCtx0 u k
                  if st.clashed then return (st, wc, wl, nAlloc, false)
                for ρ in sctx0.st.loops.getD r {} do
                  st := st.addLoop wCtx0 u ρ
                  if st.clashed then return (st, wc, wl, nAlloc, false)
              | none =>
                let (u, st1) := initRootNode wCtx0 st r
                nAlloc := nAlloc + 1
                wc := wc.insert r u
                wl := wl.push u
                st := st1
                if st.clashed then return (st, wc, wl, nAlloc, false)
            return (st, wc, wl, nAlloc, true))
            (fun r => [("roots", .nat roots.size), ("added_roots", .nat addedRoots),
                       ("new_alloc", .nat r.2.2.2.1), ("ok", .bool r.2.2.2.2),
                       ("qsize", .nat r.1.labelQueue.size)])
          if warmOk then
            let wCtx : CoupledSearchCtx := { sctx0 with
              critNomRoot := wCrit', graftBan := ban, distinctNoms := wDist, nodeFirst := wNf,
              maxLocalNodes := max maxNodes (roots.size + 4096) }
            let (resW, _whyW) := Observability.timed "coupled.crit_abox.warm_round" (fun _ => Id.run do
              let sPrep := if newAlloc > 0 || sW.qHead < sW.labelQueue.size then
                seedCritNomEdges wCtx sW
              else sW
              if sPrep.clashed then return (SatCritRes.clashed, "seed")
              match (searchSatAuxCrit c wCtx {} true bud sPrep 2).1 with
              | .sat sNew => return (SatCritRes.sat sNew, "sat")
              | .clashed => return (SatCritRes.clashed, "search")
              | .incomplete => return (SatCritRes.incomplete, "incomplete"))
              (fun r => [("roots", .nat roots.size), ("budget", .nat bud), ("result", .str r.2)])
            if let .sat sNew := resW then
              warmHit? := some (sNew, wDist, wNf, wCrit', wLoc')
      if let some hit := warmHit? then
        winRes? := some hit
        prevRootCount := roots.size
        rootsDirty := false
      else
        let canExtend := sDistRootCount > 0 && sDistValid && !sDist.clashed && !stateHitsNewBan sDist pendingSDistBan
        if canExtend then
          -- Reuse `sDist` with RC = 1 so new root allocations and propagation mutate in place.
          let mut sBase := sDist
          sDist := SatState.empty
          sAllowInit? := none
          critNomRoot := lastSDistCtx.critNomRoot
          let baseNodes := sBase.rep.size
          let addedRoots := roots.size - sDistRootCount
          for i in [sDistRootCount:roots.size] do
            let r := roots[i]!
            let u := baseNodes + (i - sDistRootCount)
            critNomRoot := critNomRoot.insert r u
          sctx := { sctx0 with critNomRoot, graftBan := ban, maxLocalNodes := max maxNodes (roots.size + 4096) }
          let (sBase', rLoc) := Observability.timed "coupled.crit_abox.init_s" (fun _ => Id.run do
            let mut st := sBase
            let mut rLoc := rootLocal
            for i in [sDistRootCount:roots.size] do
              let (u, st1) := initRootNode sctx st roots[i]!
              rLoc := rLoc.push u
              st := st1
            return (st, rLoc)) (fun sr => [("roots", .nat roots.size), ("added_roots", .nat addedRoots),
                                            ("incremental", .bool true), ("qsize", .nat sr.1.labelQueue.size)])
          sBase := sBase'
          rootLocal := rLoc
          if sBase.clashed then return none
          sDist := Observability.timed "coupled.crit_abox.seed_dist"
            (fun _ => seedCritNomEdges { sctx with distinctNoms := true } sBase)
            (fun sd => [("roots", .nat roots.size), ("incremental", .bool true),
                        ("clashed", .bool sd.clashed), ("qsize", .nat sd.labelQueue.size),
                        ("nodes", .nat sd.rep.size)])
          sDistValid := !sDist.clashed
          if sDist.clashed then distDead := true
          sAllowInit? := if !sDist.clashed then some sDist else none
        else
          critNomRoot := {}
          for i in [0:roots.size] do
            critNomRoot := critNomRoot.insert roots[i]! i
          sctx := { sctx0 with critNomRoot, graftBan := ban, maxLocalNodes := max maxNodes (roots.size + 4096) }
          sDist := SatState.empty
          sAllowInit? := none
          let (sFresh, rLoc) := Observability.timed "coupled.crit_abox.init_s" (fun _ =>
            buildFreshInitState sctx roots)
            (fun sr => [("roots", .nat roots.size), ("added_roots", .nat (roots.size - sDistRootCount)),
                        ("incremental", .bool false), ("qsize", .nat sr.1.labelQueue.size)])
          rootLocal := rLoc
          -- Rebuild `critNomRoot` from actual allocated indices in case anything shifted.
          critNomRoot := {}
          for i in [0:roots.size] do
            critNomRoot := critNomRoot.insert roots[i]! rootLocal[i]!
          sctx := { sctx with critNomRoot }
          if sFresh.clashed then return none
          -- Move `sFresh` with RC = 1 into `seedCritNomEdges` (no CoW copy of the root state).
          sDist := Observability.timed "coupled.crit_abox.seed_dist"
            (fun _ => seedCritNomEdges { sctx with distinctNoms := true } sFresh)
            (fun sd => [("roots", .nat roots.size), ("incremental", .bool false),
                        ("clashed", .bool sd.clashed), ("qsize", .nat sd.labelQueue.size),
                        ("nodes", .nat sd.rep.size)])
          sDistValid := !sDist.clashed
          if sDist.clashed then distDead := true
          sAllowInit? := if !sDist.clashed then some sDist else none
        lastSDistCtx := sctx
        sDistRootCount := roots.size
        pendingSDistBan := #[]
        prevRootCount := roots.size
        rootsDirty := false
    else
      sctx := { sctx with maxLocalNodes := max maxNodes (roots.size + 4096) }
    match winRes? with
    | some (sNew, wDist, wNf, wCrit, wLoc) =>
      let (rs', inR', grown) := collectGrown sNew roots inR
      roots := rs'; inR := inR'
      if grown then
        prevWin? := some (sNew, wDist, wNf, wCrit, wLoc)
        dead := Array.replicate variants.size false
        rootsDirty := true
      else
        let wCtx : CoupledSearchCtx := { sctx0 with
          critNomRoot := wCrit, graftBan := ban, distinctNoms := wDist, nodeFirst := wNf,
          maxLocalNodes := max maxNodes (roots.size + 4096) }
        return some (finalizeSat sNew roots wLoc ban inR wCtx)
    | none =>
      -- Four search variants at this budget, first success wins: keep named individuals distinct
      -- (preferred: per-class queries run against this model) or allow identifications, each
      -- rule-first or node-first. If any `distinctNoms` variant clashes, skip all `distinctNoms`
      -- variants for the rest of the search (growing `roots` only adds constraints).
      let (res, winMeta?, dead', distDead', sAllowInit', _why) := Observability.timed "coupled.crit_abox.round" (fun _ => Id.run do
        let mut why : Array String := #[]
        let mut allowClashed := true
        let mut d := dead
        let mut dd := distDead
        let mut sAllow? := sAllowInit?
        for vi in [0:variants.size] do
          let (dist, nf) := variants[vi]!
          if d[vi]! || (dist && dd) then continue
          let mut sStart := sDist
          if !dist then
            match sAllow? with
            | some sa => sStart := sa
            | none =>
              let (sFresh, _) := buildFreshInitState sctx roots
              let sa := if sFresh.clashed then sFresh
                else seedCritNomEdges { sctx with distinctNoms := false } sFresh
              sAllow? := some sa
              sStart := sa
          if sStart.clashed then
            why := why.push s!"v{vi}:seed"
            d := d.set! vi true
            if dist then dd := true
            continue
          match (searchSatAuxCrit c { sctx with distinctNoms := dist, nodeFirst := nf } {} true bud sStart 2).1 with
          | SatCritRes.sat sNew => return (SatCritRes.sat sNew, some (dist, nf), d, dd, sAllow?, why)
          | SatCritRes.clashed =>
            why := why.push s!"v{vi}:search"
            d := d.set! vi true
            if dist then dd := true
          | SatCritRes.incomplete =>
            why := why.push s!"v{vi}:incomplete"
            if !dist then allowClashed := false
        return (if allowClashed then SatCritRes.clashed else SatCritRes.incomplete, none, d, dd, sAllow?, why))
        (fun r => [("roots", .nat roots.size), ("budget", .nat bud), ("level", .nat lvl),
                   ("variants", .str (String.intercalate "," r.2.2.2.2.2.toList)),
                   ("dist_start_clashed", .bool sDist.clashed),
                   ("result", .str (match r.1 with | .sat _ => "sat" | .clashed => "clashed" | .incomplete => "incomplete"))])
      dead := dead'
      distDead := distDead'
      sAllowInit? := sAllowInit'
      match res with
      | .clashed => return none
      | .incomplete =>
        if lvl ≥ levels then return none
        lvl := lvl + 1
        maxNodes := maxNodes * 2
        bud := bud * 4
      | .sat sNew =>
        -- Active nominal nodes whose local copies carry extra labels must be overridden too.
        let (rs', inR', grown) := collectGrown sNew roots inR
        roots := rs'; inR := inR'
        if grown then
          let (wDist, wNf) := winMeta?.getD (true, false)
          prevWin? := some (sNew, wDist, wNf, critNomRoot, rootLocal)
          dead := Array.replicate variants.size false
          rootsDirty := true
        else
          return some (finalizeSat sNew roots rootLocal ban inR sctx)
  return none

end Sabrina.OWL2.SatGraph.Coupled
