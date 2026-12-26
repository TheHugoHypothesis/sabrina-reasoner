import Sabrina.Engines.Coupled.Step.Merge
import Sabrina.Engines.Coupled.Step.Graft
import Sabrina.Engines.Coupled.Step.Reuse
import Sabrina.Engines.Coupled.Step.Absorb

/-! Unwitnessed existentials and at-leasts on local nodes (priority 3). -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Witness `∃ρ.f` at `u` when no at-most or nominal is involved: graft, reuse a node, or allocate one.
The state is used linearly up to the fresh node, so no copy of it is kept. -/
def witnessSimply (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache) (allowGraft : Bool)
    (s : SatState) (u ρ f : Nat) (fromSome deferChains : Bool) (repairFuel rem : Nat) :
    SatStepRes × Nat := Id.run do
  if allowGraft then
    if let some s1 := graftWitness? c sctx cache s u ρ f 1 fromSome false deferChains s.try? then
      return (.tail s1 repairFuel, rem)
  let seedArr := witnessSeeds c sctx s u ρ f
  if let some s1 := reuseNode? c sctx s u ρ f 1 seedArr fromSome false false deferChains s.try? then
    return (.tail s1 repairFuel, rem)
  if s.rep.size ≥ sctx.maxLocalNodes then return (.incomplete, rem)
  let (uNew, s2) := s.allocSeeded c sctx f seedArr true
  return (.tail (s2.addEdge c sctx u ρ f 1 (.localNode uNew)) repairFuel, rem)

/-- Find one open existential before any branching and witness it, unless an at-most, an at-least
above one or a nominal is involved. Runs outside the per-node loops, so the step hands over the only
reference to the state instead of one copy per nested loop. -/
def eagerExists (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache) (allowGraft : Bool)
    (s0 : SatState) (deferChains : Bool) (repairFuel rem : Nat) : Phase := Id.run do
  let mut s := s0
  let t := c.table
  let m := s.rep.size
  let mut needMax := false
  let mut pos2 := s.loOf 2
  for _ in [pos2:m] do
    let u := s.nextDirty 2 pos2 (min m (s.hiOf 2))
    if u ≥ min m (s.hiOf 2) then break
    pos2 := u + 1
    if (s.mergedInto.getD u none).isSome then continue
    let dirty := s.nodeDirty.getD u 31
    if (dirty &&& 4) != 0 then
      if (s.oblList[u]!).any (fun j => match t.nodes.getD j .top with | .max .. => true | _ => false) then
        needMax := true; break
      else
        s := { s with nodeDirty := s.nodeDirty.set! u (dirty &&& 27) }
  if !needMax then
    let mut foundExist? : Option (Nat × Nat × Nat × Bool) := none
    let mut pos3 := s.loOf 3
    for _ in [pos3:m] do
      let u := s.nextDirty 3 pos3 (min m (s.hiOf 3))
      if u ≥ min m (s.hiOf 3) then break
      pos3 := u + 1
      if foundExist?.isSome then break
      if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 8) == 0 then continue
      let lab := s.labels[u]!
      let loU := s.loops[u]!
      let edges := s.out[u]!
      let oblU := s.oblList[u]!
      let mut existCnt := 0
      let mut hasMultiMin := false
      for j in oblU do
        match t.nodes.getD j .top with
        | .some .. => existCnt := existCnt + 1
        | .min cnt _ _ =>
          if cnt == 1 then existCnt := existCnt + 1
          else if cnt ≥ 2 then hasMultiMin := true
        | _ => pure ()
      if hasMultiMin then
        needMax := true; break
      if existCnt == 0 then
        s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 23) }
        continue
      let orderedObl := if existCnt ≥ 2 && oblU.size ≤ 64 then specificFirst c sctx oblU else oblU
      for j in orderedObl do
        let rf? : Option (Nat × Nat × Bool) := match t.nodes.getD j .top with
          | .some ρ f => some (ρ, f, true)
          | .min 1 ρ f => some (ρ, f, false)
          | _ => none
        if let some (ρ, f, fromSome) := rf? then
          let sat := (!loU.isEmpty && loU.contains ρ && lab.contains f) ||
            edges.any (fun e => e.role == ρ && e.filler == f) ||
            edges.any fun e =>
              (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
              s.targetHas sctx e.target f
          let predSat := fromSome && u != 0 && !hasPosNomList c (s.labelList[u]!) && s.parentsWitness sctx u ρ f
          if !sat && !predSat then
            let sup := sctx.ix.superRoles.getD ρ #[]
            let hasRelMax := (s.labelList[u]!).any fun jj =>
              match t.nodes.getD jj .top with
              | .max _ sRole _ => sup.contains sRole
              | _ => false
            let isNomCase := s.hasNom.getD u false ||
              (match t.nodes.getD f .top with | .atom (.nom _ true) => true | _ => false)
            if hasRelMax || isNomCase then
              needMax := true
            else
              foundExist? := some (u, ρ, f, fromSome)
            break
      if foundExist?.isNone && !needMax then
        s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 23) }
    if !needMax then
      if let some (u, ρ, f, fromSome) := foundExist? then
        return .done (witnessSimply c sctx cache allowGraft s u ρ f fromSome deferChains repairFuel rem)
  return .next s rem

/-- Whether some existential or at-least of `u` has no witness yet (a quick test, before ordering). -/
def hasOpenExist (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u : Nat) : Bool :=
  let t := c.table
  let lab := s.labels[u]!
  let lo := s.loops[u]!
  let edges := s.out[u]!
  (s.oblList[u]!).any fun j => match t.nodes.getD j .top with
    | .some ρ f =>
      !(lo.contains ρ && lab.contains f) &&
      !(edges.any fun e =>
        (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
        s.targetHas sctx e.target f)
    | .min cnt ρ f =>
      cnt != 0 &&
      !(cnt == 1 && lo.contains ρ && lab.contains f) &&
      !(cnt == 1 && edges.any fun e =>
        (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
        s.targetHas sctx e.target f) &&
      !(edges.any (fun e => e.role == ρ && e.filler == f && e.count ≥ cnt))
    | _ => false

/-- The witnesses obligation `j` of `u` still needs: role, filler and count (`0`: it cannot be met). -/
def missingWitness? (c : CoreTBox p) (sctx : CoupledSearchCtx) (s : SatState) (u j : Nat) :
    Option (Nat × Nat × Nat) :=
  let t := c.table
  let lab := s.labels[u]!
  let lo := s.loops[u]!
  let edges := s.out[u]!
  match t.nodes.getD j .top with
    | .some ρ f =>
      let sat := (!lo.isEmpty && lo.contains ρ && lab.contains f) ||
        edges.any (fun e => e.role == ρ && e.filler == f) ||
        edges.any fun e =>
          (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
          s.targetHas sctx e.target f
      -- Predecessor witnessing (mirrors `checkLocalModel`): every local parent carries `f`
      -- via `ρ'⁻ ⊑ ρ`; never at the query root `0`.
      let predSat := u != 0 && !hasPosNomList c (s.labelList[u]!) && s.parentsWitness sctx u ρ f
      if sat || predSat then none else some (ρ, f, 1)
    | .min cnt ρ f =>
      if cnt == 0 ||
         (cnt == 1 && !lo.isEmpty && lo.contains ρ && lab.contains f) ||
         edges.any (fun e => e.role == ρ && e.filler == f && e.count ≥ cnt) then none
      else
        let nSat := sctx.st.rep.size
        let keyNom := fun (e : LocalEdge) => match e.target with
          | .localNode u' =>
            ((s.labelList.getD u' #[]).foldl (init := (none : Option Nat)) fun best k =>
              match t.nodes.getD k .top with
              | .atom (.nom _ true) =>
                match sctx.st.nodeOf[k]? with
                | some r =>
                  if sctx.satActive.getD r false then
                    some (match best with | some b => min b r | none => r)
                  else best
                | none => best
              | _ => best).getD (nSat + u')
          | .satNode v' => sctx.ctx.stCanonArr.getD v' v'
        let haveNonNom := (collectMinWitnesses [] (fun e =>
          let (tLab, tNom) := s.targetInfo sctx e.target
          !tNom && (sctx.ix.superRoles.getD e.role #[]).contains ρ && tLab.contains f)
          edges.toList).foldl (fun acc e => acc + e.count) 0
        let haveNom := (collectMinNomWitnesses [] keyNom (fun e =>
          let (tLab, tNom) := s.targetInfo sctx e.target
          tNom && (sctx.ix.superRoles.getD e.role #[]).contains ρ && tLab.contains f)
          edges.toList).length
        let haveNomEdges := edges.filter fun e =>
          let (tLab, tNom) := s.targetInfo sctx e.target
          tNom && e.role == ρ && e.filler == f && e.count == 1 && tLab.contains f
        let haveNomDistinct := (collectMinNomWitnesses [] keyNom (fun e =>
          let (tLab, tNom) := s.targetInfo sctx e.target
          tNom && e.role == ρ && e.filler == f && e.count == 1 && tLab.contains f)
          edges.toList).length
        -- Predecessor witnessing (`PredMin`): under an at-most on a super-role of `ρ`, every
        -- local parent carrying `f` via `ρ'⁻ ⊑ ρ` counts as one of the `cnt` witnesses.
        let supR := sctx.ix.superRoles.getD ρ #[]
        let predPart := u != 0 && !hasPosNomList c (s.labelList[u]!) && s.parentsWitness sctx u ρ f &&
          (s.labelList[u]!).any fun jj => match t.nodes.getD jj .top with
            | .max _ sRole _ => supR.contains sRole
            | _ => false
        let predMinSat := predPart && (cnt ≤ 1 || edges.any fun e =>
          let (tLab, tNom) := match e.target with
            | .localNode u' => (s.labels[u']!, hasPosNomList c (s.labelList.getD u' #[]))
            | .satNode v => (sctx.st.labels.getD v {}, sctx.ctx.stHasNom.getD v false)
          !tNom && (sctx.ix.superRoles.getD e.role #[]).contains ρ && tLab.contains f &&
            cnt ≤ e.count + 1)
        let sat := predMinSat ||
          (cnt == 1 && lo.contains ρ && lab.contains f) ||
          (cnt == 1 && edges.any fun e =>
            (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
            s.targetHas sctx e.target f) ||
          edges.any (fun e => e.role == ρ && e.filler == f && e.count ≥ cnt) ||
          (haveNonNom + haveNom ≥ cnt)
        if sat then none
        else if predPart then some (ρ, f, cnt - 1)
        else if cnt ≥ 2 && haveNomEdges.size > haveNomDistinct then some (ρ, f, 0)
        -- Witness only the shortfall (`sctx.minShortfall`); the fallback search witnesses
        -- the full count.
        else some (ρ, f, if sctx.minShortfall then cnt - (haveNonNom + haveNom) else cnt)
    | _ => none

/-- Whether a new witness of `f` may carry a nominal: it has one already, or `f` contains one. A
multi-count edge would then clash as soon as the witness picks the nominal. -/
def mayHitNominal (c : CoreTBox p) (sctx : CoupledSearchCtx) (f : Nat) : Bool :=
  let t := c.table
  match toldDisjunction? c sctx f with
  | none => false
  | some dRoot => Id.run do
    let mut stk : Array Nat := #[dRoot]
    let mut steps := 0
    while !stk.isEmpty && steps < 64 do
      steps := steps + 1
      let cur := stk.back!
      stk := stk.pop
      match t.nodes.getD cur .top with
      | .disj l r => stk := stk.push r; stk := stk.push l
      | .atom (.nom _ true) => return true
      | _ => pure ()
    return false

/-- Witness `ρ.f` at `u` with a new node. One edge carries the whole count first; if that clashes, or
is bound to, the count is split by adding a witness of count one. -/
def freshWitness (c : CoreTBox p) (sctx : CoupledSearchCtx) (search : SearchFn) (s : SatState)
    (u ρ f cnt : Nat) (seedArr : Array Nat) (repairFuel rem : Nat) : SatStepRes × Nat := Id.run do
  if s.rep.size ≥ sctx.maxLocalNodes then return (.incomplete, rem)
  if cnt < 2 || !sctx.hasAnyNom then
    let (uNew, s2) := s.allocSeeded c sctx f seedArr true
    return (.tail (s2.addEdge c sctx u ρ f cnt (.localNode uNew)) repairFuel, rem)
  let splitOne := fun (_ : Unit) =>
    let (uSplit, s2b) := s.allocSeeded c sctx f seedArr false
    s2b.addEdge c sctx u ρ f 1 (.localNode uSplit)
  let (uNew, s2) := s.allocSeeded c sctx f seedArr true
  if sctx.hasNomInDisj && cnt ≤ 8 && (s2.hasNom.getD uNew false || mayHitNominal c sctx f) then
    return (.tail (splitOne ()) repairFuel, rem)
  let (rFull, remFull) := search sctx rem (s2.addEdge c sctx u ρ f cnt (.localNode uNew)) repairFuel
  match rFull with
  | .sat g => return (.sat g, remFull)
  | .satCrit sc => return (.satCrit sc, remFull)
  | .clashed =>
    if cnt ≥ 2 && remFull > 0 && sctx.hasAnyNom then
      return (.tail (splitOne ()) repairFuel, remFull)
    else
      return (.clashed, remFull)
  | .incomplete => return (.incomplete, remFull)

/-- Witness `cnt` times `ρ.f` for obligation `j` of `u`. Commits to the best strategy instead of
branching over all of them. With `inPlace`, a change that clashes gives `.retry`. -/
def witnessObligation (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache)
    (search : SearchFn) (inPlace allowGraft existBeforeDisj deferChains : Bool) (s : SatState)
    (u j existCnt ρ f cnt : Nat) (repairFuel rem0 : Nat) : SatStepRes × Nat := Id.run do
  let mut rem := rem0
  if cnt == 0 then return (.clashed, rem)
  let t := c.table
  let sup := sctx.ix.superRoles.getD ρ #[]
  let (fromSome, fromExist, origCnt) := match t.nodes.getD j .top with
    | .some .. => (true, true, 1)
    | .min c' _ _ => (false, true, c')
    | _ => (false, false, 0)
  let hasRelMax : Bool := (s.labelList[u]!).any fun jj =>
    match t.nodes.getD jj .top with
    | .max _ sRole _ => sup.contains sRole
    | _ => false
  let inc := s.inn[u]!
  if fromSome && hasRelMax && u != 0 && !inc.isEmpty && !hasPosNomList c (s.labelList[u]!) &&
      inc.all (fun (rIn, _) =>
        (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ) then
    match witnessByPredecessor c sctx search s u f deferChains repairFuel rem with
    | .done r => return r
    | .skip rem' => rem := rem'
  -- An at-least above an unqualified at-most on a super-role clashes at once.
  let minMaxClash := origCnt ≥ 2 && (s.labelList[u]!).any fun jj =>
    match t.nodes.getD jj .top with
    | .max m sRole d =>
      origCnt > m && sup.contains sRole &&
        (match t.nodes.getD d .top with | .top => true | _ => false)
    | _ => false
  if minMaxClash then
    return (.clashed, rem)
  if fromExist && origCnt == 1 && cnt == 1 then
    if let some r := forcedSuccessor? c sctx s u ρ f deferChains repairFuel rem then return r
    if let some r := forcedPredecessor? c sctx s u ρ f deferChains repairFuel rem then return r
  if fromExist && hasRelMax && cnt == 1 then
    match absorbInSuccessor c sctx search s u ρ f deferChains repairFuel rem with
    | .done r => return r
    | .skip rem' => rem := rem'
  if !existBeforeDisj && existCnt ≥ 16 && fromSome && cnt == 1 && !hasRelMax && !sctx.hasAnyNom &&
      !s.hasNom.getD u false && !edgeHasCharClash sctx ρ false then
    match poolInSuccessor c sctx search s u ρ f deferChains repairFuel rem with
    | .done r => return r
    | .skip rem' => rem := rem'
  -- In place, a change is run on the only reference to the state, after the choice; else it is tried at once.
  let take := fun (change : SatState → SatState) =>
    if inPlace then some change else (s.try? change).map fun s1 _ => s1
  let result := fun (s1 : SatState) => (if s1.clashed then .retry else .tail s1 repairFuel, rem)
  if cnt ≤ 1 && !sctx.critNomRoot.isEmpty then
    if let some change := witnessAtNominalRoot? c sctx s u ρ f deferChains take then return result (change s)
  if allowGraft then
    if let some change := graftWitness? c sctx cache s u ρ f cnt fromSome hasRelMax deferChains take then
      return result (change s)
  let seedArr := witnessSeeds c sctx s u ρ f
  let reused? :=
    if existBeforeDisj then reuseNode? c sctx s u ρ f cnt seedArr fromSome hasRelMax true deferChains take
    else reuseExact? c sctx s u ρ f cnt seedArr deferChains take
  if let some change := reused? then return result (change s)
  return freshWitness c sctx search s u ρ f cnt seedArr repairFuel rem

/-- Witness the first open existential or at-least on the local nodes `lo ≤ u < hi`. It is witnessed after the loop,
which holds a second reference to the state. -/
def witnessExistentials (c : CoreTBox p) (sctx : CoupledSearchCtx) (cache : CoupledSubGraphCache)
    (search : SearchFn) (inPlace allowGraft existBeforeDisj deferChains : Bool) (lo hi : Nat)
    (s0 : SatState) (repairFuel rem : Nat) : Phase := Id.run do
  let mut s := s0
  let t := c.table
  let mut pos6 := max lo (s.loOf 3)
  let mut open? : Option (Nat × Nat × Nat × Nat × Nat × Nat) := none
  for _ in [pos6:hi] do
    let u := s.nextDirty 3 pos6 (min hi (s.hiOf 3))
    if u ≥ min hi (s.hiOf 3) then break
    pos6 := u + 1
    if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 8) == 0 then continue
    let oblU := s.oblList[u]!
    -- Fast skip `specificFirst`: only sort when `u` has ≥ 2 existentials and at least one is unwitnessed.
    let existCnt := oblU.foldl (init := 0) fun acc j =>
      match t.nodes.getD j .top with
      | .some .. => acc + 1
      | .min cnt _ _ => if cnt == 0 then acc else acc + 1
      | _ => acc
    if existCnt == 0 then
      if u < s.nodeDirty.size then s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 23) }
      continue
    if !hasOpenExist c sctx s u then
      if u < s.nodeDirty.size then s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 23) }
      continue
    let orderedObl := if existCnt ≥ 2 && oblU.size ≤ 64 then specificFirst c sctx oblU else oblU
    let missing? := orderedObl.findSome? fun j => (missingWitness? c sctx s u j).map (j, ·)
    if let some job := missing? then
      open? := some (u, existCnt, job)
      break
    if u < s.nodeDirty.size then
      s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 23) }
  match open? with
  | none => return .next s rem
  | some (u, existCnt, j, ρ, f, cnt) =>
    return .done (witnessObligation c sctx cache search inPlace allowGraft existBeforeDisj deferChains
      s u j existCnt ρ f cnt repairFuel rem)

end Sabrina.OWL2.SatGraph.Coupled
