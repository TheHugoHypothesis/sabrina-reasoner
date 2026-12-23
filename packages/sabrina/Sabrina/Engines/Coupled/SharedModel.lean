import Sabrina.Engines.Coupled.SatSearch

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-! ### 6. Shared Multi-Root Certified Local Completion Graphs (`buildSharedLocalModel`) -/

private def flattenDisjLeaves (t : Table) : Nat → Nat → Array Nat
  | 0, j => #[j]
  | fuel + 1, j =>
    match t.nodes.getD j .top with
    | .disj l r => flattenDisjLeaves t fuel l ++ flattenDisjLeaves t fuel r
    | _ => #[j]

private def collectUnsupDualsShared (c : CoreTBox p) (sctx : CoupledSearchCtx) : Nat → Nat → Array Nat
  | 0, _ => #[]
  | fuel + 1, k =>
    if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r =>
        collectUnsupDualsShared c sctx fuel l ++ collectUnsupDualsShared c sctx fuel r
      | _ =>
        if sctx.isUnsupArr.getD k false then
          match sctx.dualOf.getD k none with
          | some nk => #[nk]
          | none => #[]
        else #[]
    else #[]

private def checkUnsupRefutedShared (c : CoreTBox p) (sctx : CoupledSearchCtx) (lab : Std.HashSet Nat) :
    Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if decide (k < c.table.concepts.size) &&
       !sctx.isUnsupArr.getD k false &&
       !lab.contains k then true
    else if (match sctx.dualOf.getD k none with
        | some nk => lab.contains nk
        | none => false) then true
    else if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r =>
        checkUnsupRefutedShared c sctx lab fuel l || checkUnsupRefutedShared c sctx lab fuel r
      | _ => false
    else false

private def unsupConjKeyShared (t : Table) (isUnsupArr : Array Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
    if decide (k < t.concepts.size) && !isUnsupArr.getD k false then some k
    else if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r =>
        (unsupConjKeyShared t isUnsupArr fuel l).orElse fun _ => unsupConjKeyShared t isUnsupArr fuel r
      | _ => none
    else none

/-- Extracted Step 6 chain-universal propagation for `buildSharedLocalModel`:
    precomputes local/graft adjacency once, seeds dense pair IDs without RC-copying
    inner `HashSet`s, and runs per-pair packed-`Nat` BFSes in parallel across workers. -/
private def sharedStep6Run (sctx : CoupledSearchCtx) (auto : RoleAuto)
    (curM maxNodes repSize : Nat) (critNodes : Array Nat)
    (labels : Array (Std.HashSet Nat))
    (out : Array (Array LocalEdge)) (inn : Array (Array (Nat × Nat)))
    (loops : Array (Std.HashSet Nat)) (bad : Array Bool)
    (affAlls : Array (Array (Nat × Nat)))
    (onlyPairs? : Option (Std.HashSet Nat) := none) :
    Array (Nat × Nat) × Array Nat × Array Nat := Id.run do
  let stride := max 1 auto.numStates
  let gStride := sctx.ctx.visNodeStrideG
  let qStride := sctx.ctx.visNodeStrideQ
  let numRoles := sctx.ix.superRoles.size
  let useFlatStep := numRoles > 0 && stride * numRoles ≤ 2_000_000
  let stepFlat : Array Nat :=
    if useFlatStep then Id.run do
      let mut arr := Array.replicate (stride * numRoles) 0
      for q in [0:stride] do
        let base := q * numRoles
        for (a, q') in auto.step.getD q {} do
          if a < numRoles then
            arr := arr.set! (base + a) (q' + 1)
      return arr
    else #[]
  let stepAt (q r : Nat) : Option Nat :=
    if useFlatStep && r < numRoles then
      let v1 := stepFlat[q * numRoles + r]!
      if v1 == 0 then none else some (v1 - 1)
    else (auto.step.getD q {})[r]?
  let m0 := critNodes.size
  -- Precompute active non-bad local-to-local adjacency and `.satNode` graft edges once.
  let mut locAdj : Array (Array (Nat × Nat)) := Array.replicate curM #[]
  let mut satAdj : Array (Array (Nat × Nat)) := Array.replicate curM #[]
  for u in [0:curM] do
    if bad.getD u true then continue
    let mut ls : Array (Nat × Nat) := #[]
    let mut ss : Array (Nat × Nat) := #[]
    for e in out[u]! do
      match e.target with
      | .localNode u' =>
        if u' < curM && !bad.getD u' true then ls := ls.push (e.role, u')
      | .satNode v =>
        ss := ss.push (e.role, v)
    for (rIn, u') in inn[u]! do
      if u' < curM && !bad.getD u' true then
        ls := ls.push (sctx.ix.inverse.getD rIn rIn, u')
    for a in loops[u]! do
      ls := ls.push (a, u)
    if !ls.isEmpty then locAdj := locAdj.set! u ls
    if !ss.isEmpty then satAdj := satAdj.set! u ss
  let mut pairIdx : Std.HashMap Nat Nat := {}
  let mut touchedPairs : Array (Nat × Nat) := #[]
  let mut pairSeeds : Array (Array Nat) := #[]
  let mut missSatV : Std.HashSet Nat := {}
  let mut missSatList : Array Nat := #[]
  let mut nullAdds : Array (Nat × Nat) := #[]
  let mut badNodes : Array Nat := #[]
  let hasStChain := !sctx.ctx.stChainAlls.isEmpty || !sctx.ctx.visByNode.isEmpty
  for u in [0:curM] do
    if bad.getD u true then continue
    let mut uBad := false
    let allsU := affAlls.getD u #[]
    if !allsU.isEmpty then
      let lsU := locAdj[u]!
      let ssU := satAdj[u]!
      let hasAnyStep := !lsU.isEmpty || !ssU.isEmpty
      if hasAnyStep then
        let labU := labels[u]!
        for (ρ', g') in allsU do
          if uBad then break
          let q0 := auto.init.getD ρ' 0
          if auto.nullable.getD q0 false && !labU.contains g' then
            nullAdds := nullAdds.push (u, g')
          let step0Empty := !useFlatStep && (auto.step.getD q0 {}).isEmpty
          if !step0Empty then
            let pKey := ρ' * gStride + g'
            let wantPair := match onlyPairs? with | none => true | some s => s.contains pKey
            if wantPair && !ssU.isEmpty then
              for (r, v) in ssU do
                if let some q' := stepAt q0 r then
                  let cv := sctx.ctx.stCanonArr.getD v v
                  let inSt := checkArrMemSorted (· < ·) sctx.ctx.visByNode cv (pKey * qStride + q')
                  if !inSt then
                    if !sctx.ctx.stHasNom.getD v false && repSize + missSatList.size < maxNodes then
                      if !missSatV.contains v then
                        missSatV := missSatV.insert v
                        missSatList := missSatList.push v
                    else
                      uBad := true; break
            if wantPair && !uBad && !lsU.isEmpty then
              let pgKey := pKey
              let mut pidOpt : Option Nat := none
              for (a, u') in lsU do
                if let some q' := stepAt q0 a then
                  let pk := u' * stride + q'
                  match pidOpt with
                  | some pid =>
                    pairSeeds := pairSeeds.modify pid (·.push pk)
                  | none =>
                    match pairIdx[pgKey]? with
                    | some pid =>
                      pidOpt := some pid
                      pairSeeds := pairSeeds.modify pid (·.push pk)
                    | none =>
                      let pid := touchedPairs.size
                      pidOpt := some pid
                      pairIdx := pairIdx.insert pgKey pid
                      touchedPairs := touchedPairs.push (ρ', g')
                      pairSeeds := pairSeeds.push #[pk]
    if uBad then
      badNodes := badNodes.push u
      continue
    if hasStChain then
      for (r, v) in satAdj[u]! do
        let cv := sctx.ctx.stCanonArr.getD v v
        let a := sctx.ix.inverse.getD r r
        for (ρ', g') in sctx.ctx.stChainAlls.getD cv #[] do
          let pgKey := ρ' * gStride + g'
          if (match onlyPairs? with | none => true | some s => s.contains pgKey) then
            let q0 := auto.init.getD ρ' 0
            if let some q' := stepAt q0 a then
              let pk := u * stride + q'
              match pairIdx[pgKey]? with
              | some pid =>
                pairSeeds := pairSeeds.modify pid (·.push pk)
              | none =>
                let pid := touchedPairs.size
                pairIdx := pairIdx.insert pgKey pid
                touchedPairs := touchedPairs.push (ρ', g')
                pairSeeds := pairSeeds.push #[pk]
        if useFlatStep && a < numRoles then
          for x in sctx.ctx.visByNode.getD cv #[] do
            let q := x % qStride
            let v1 := stepFlat[q * numRoles + a]!
            if v1 != 0 then
              let pgKey := x / qStride
              if (match onlyPairs? with | none => true | some s => s.contains pgKey) then
                let pk := u * stride + (v1 - 1)
                match pairIdx[pgKey]? with
                | some pid =>
                  pairSeeds := pairSeeds.modify pid (·.push pk)
                | none =>
                  let pid := touchedPairs.size
                  let ρ' := pgKey / gStride
                  let g' := pgKey % gStride
                  pairIdx := pairIdx.insert pgKey pid
                  touchedPairs := touchedPairs.push (ρ', g')
                  pairSeeds := pairSeeds.push #[pk]
        else
          for x in sctx.ctx.visByNode.getD cv #[] do
            let q := x % qStride
            if let some q' := (auto.step.getD q {})[a]? then
              let pgKey := x / qStride
              if (match onlyPairs? with | none => true | some s => s.contains pgKey) then
                let pk := u * stride + q'
                match pairIdx[pgKey]? with
                | some pid =>
                  pairSeeds := pairSeeds.modify pid (·.push pk)
                | none =>
                  let pid := touchedPairs.size
                  let ρ' := pgKey / gStride
                  let g' := pgKey % gStride
                  pairIdx := pairIdx.insert pgKey pid
                  touchedPairs := touchedPairs.push (ρ', g')
                  pairSeeds := pairSeeds.push #[pk]
  if touchedPairs.isEmpty then
    return (nullAdds, missSatList, badNodes)
  let flatSize := curM * stride
  let useFlat := flatSize ≤ 128_000_000
  let byteSize := (flatSize + 7) / 8
  -- Parallel per-pair BFS: NEVER capture mutable `labels` in `Task.spawn` (which would mark
  -- `labels` MT and break in-place `labels.modify`). Instead pre-filter already-known labels
  -- using read-only `sctx.st.labels[critNodes[u]]`, and filter against `labels` on main thread.
  let runSlice := fun (lo hi : Nat) => Id.run do
    let mut adds : Array (Nat × Nat) := #[]
    let mut missSats : Array (Nat × Nat) := #[]
    let mut missSeen : Std.HashSet (Nat × Nat) := {}
    let mut bads : Array Nat := #[]
    let mut visFlat : ByteArray :=
      if useFlat then Id.run do
        let mut ba := ByteArray.emptyWithCapacity byteSize
        for _ in [0:byteSize] do ba := ba.push 0
        return ba
      else ByteArray.empty
    let mut qArr : Array Nat := Array.mkEmpty 256
    for pid in [lo:hi] do
      let pg := touchedPairs[pid]!
      let g' := pg.2
      let seeds := pairSeeds[pid]!
      if useFlat then
        qArr := #[]
        for pk in seeds do
          let bIdx := pk >>> 3
          let mask : UInt8 := (1 : UInt8) <<< (pk &&& 7).toUInt8
          let b := visFlat.get! bIdx
          if (b &&& mask) == 0 then
            visFlat := visFlat.set! bIdx (b ||| mask); qArr := qArr.push pk
        let mut h := 0
        while h < qArr.size do
          let pk := qArr[h]!
          h := h + 1
          let u := pk / stride
          let q := pk % stride
          if auto.nullable.getD q false then
            let alreadyInSat := u < m0 && (sctx.st.labels.getD (critNodes[u]!) {}).contains g'
            if !alreadyInSat then
              adds := adds.push (u, g')
          let qOff := q * numRoles
          let mut uFailed := false
          let ssU := satAdj[u]!
          if !ssU.isEmpty then
            let pgKey := pg.1 * gStride + pg.2
            for (r, v) in ssU do
              if let some q' := stepAt q r then
                let cv := sctx.ctx.stCanonArr.getD v v
                if !checkArrMemSorted (· < ·) sctx.ctx.visByNode cv (pgKey * qStride + q') then
                  if !sctx.ctx.stHasNom.getD v false then
                    if !missSeen.contains (u, v) then
                      missSeen := missSeen.insert (u, v); missSats := missSats.push (u, v)
                  else
                    bads := bads.push u; uFailed := true; break
          if uFailed then continue
          if useFlatStep then
            for (a, u') in locAdj[u]! do
              if a < numRoles then
                let v1 := stepFlat[qOff + a]!
                if v1 != 0 then
                  let pk' := u' * stride + (v1 - 1)
                  let bIdx := pk' >>> 3
                  let mask : UInt8 := (1 : UInt8) <<< (pk' &&& 7).toUInt8
                  let b := visFlat.get! bIdx
                  if (b &&& mask) == 0 then
                    visFlat := visFlat.set! bIdx (b ||| mask); qArr := qArr.push pk'
          else
            let stepQ := auto.step.getD q {}
            if !stepQ.isEmpty then
              for (a, u') in locAdj[u]! do
                if let some q' := stepQ[a]? then
                  let pk' := u' * stride + q'
                  let bIdx := pk' >>> 3
                  let mask : UInt8 := (1 : UInt8) <<< (pk' &&& 7).toUInt8
                  let b := visFlat.get! bIdx
                  if (b &&& mask) == 0 then
                    visFlat := visFlat.set! bIdx (b ||| mask); qArr := qArr.push pk'
        for pk in qArr do
          visFlat := visFlat.set! (pk >>> 3) 0
      else
        let mut vis : Std.HashSet Nat := {}
        qArr := #[]
        for pk in seeds do
          if !vis.contains pk then
            vis := vis.insert pk; qArr := qArr.push pk
        let mut h := 0
        while h < qArr.size do
          let pk := qArr[h]!
          h := h + 1
          let u := pk / stride
          let q := pk % stride
          if auto.nullable.getD q false then
            let alreadyInSat := u < m0 && (sctx.st.labels.getD (critNodes[u]!) {}).contains g'
            if !alreadyInSat then
              adds := adds.push (u, g')
          let qOff := q * numRoles
          let mut uFailed := false
          let ssU := satAdj[u]!
          if !ssU.isEmpty then
            let pgKey := pg.1 * gStride + pg.2
            for (r, v) in ssU do
              if let some q' := stepAt q r then
                let cv := sctx.ctx.stCanonArr.getD v v
                if !checkArrMemSorted (· < ·) sctx.ctx.visByNode cv (pgKey * qStride + q') then
                  if !sctx.ctx.stHasNom.getD v false then
                    if !missSeen.contains (u, v) then
                      missSeen := missSeen.insert (u, v); missSats := missSats.push (u, v)
                  else
                    bads := bads.push u; uFailed := true; break
          if uFailed then continue
          if useFlatStep then
            for (a, u') in locAdj[u]! do
              if a < numRoles then
                let v1 := stepFlat[qOff + a]!
                if v1 != 0 then
                  let pk' := u' * stride + (v1 - 1)
                  if !vis.contains pk' then
                    vis := vis.insert pk'; qArr := qArr.push pk'
          else
            let stepQ := auto.step.getD q {}
            if !stepQ.isEmpty then
              for (a, u') in locAdj[u]! do
                if let some q' := stepQ[a]? then
                  let pk' := u' * stride + q'
                  if !vis.contains pk' then
                    vis := vis.insert pk'; qArr := qArr.push pk'
    return (adds, missSats, bads)
  let slices : Array (Array (Nat × Nat) × Array (Nat × Nat) × Array Nat) :=
    if touchedPairs.size < 32 then #[runSlice 0 touchedPairs.size]
    else Id.run do
      let chunks := 8
      let sz := (touchedPairs.size + chunks - 1) / chunks
      let mut tasks : Array (Task (Array (Nat × Nat) × Array (Nat × Nat) × Array Nat)) := #[]
      for k in [0:chunks] do
        let lo := k * sz
        let hi := min touchedPairs.size (lo + sz)
        if lo < hi then
          tasks := tasks.push (Task.spawn fun _ => runSlice lo hi)
      return tasks.map Task.get
  for (adds, missSats, bads) in slices do
    for (u, g') in adds do
      if !(labels[u]!).contains g' then nullAdds := nullAdds.push (u, g')
    for uB in bads do badNodes := badNodes.push uB
    for (u, v) in missSats do
      if !missSatV.contains v then
        if repSize + missSatList.size < maxNodes then
          missSatV := missSatV.insert v
          missSatList := missSatList.push v
        else
          badNodes := badNodes.push u
  return (nullAdds, missSatList, badNodes)

/-- Whether the named node `u` can keep a `≤ cnt s` label: all its `s`-edges count, whatever their
    target, and an incoming one needs a named source that `u` points back to. -/
private def namedMaxOk (t : Table) (sctx : CoupledSearchCtx) (satToLoc : Std.HashMap Nat Nat)
    (bad : Array Bool) (out : Array (Array LocalEdge)) (inn : Array (Array (Nat × Nat)))
    (loops : Array (Std.HashSet Nat)) (hasNom : Array Bool) (ll : Array Nat) (u cnt s : Nat) : Bool :=
  let selfCanon := ll.all fun jn =>
    match t.nodes.getD jn .top with
    | .atom (.nom _ true) =>
      match sctx.st.nodeOf[jn]? with
      | some r => satToLoc[r]? == some u
      | none => false
    | _ => true
  let incOk := (inn[u]!).all fun p =>
    bad.getD p.2 true ||
    !(sctx.ix.superRoles.getD (sctx.ix.inverse.getD p.1 p.1) #[]).contains s ||
    (selfCanon && hasNom.getD p.2 false &&
      (out[u]!).any fun e' =>
        (sctx.ix.superRoles.getD e'.role #[]).contains s && e'.target == .localNode p.2)
  let loOk := (loops[u]!).fold (init := true) fun acc ρ =>
    acc && !(sctx.ix.superRoles.getD ρ #[]).contains s
  let outCnt := (out[u]!).foldl (init := 0) fun acc e =>
    if (sctx.ix.superRoles.getD e.role #[]).contains s then acc + e.count else acc
  incOk && loOk && outCnt ≤ cnt

/-- Extracted Step 8 pre-compaction hygiene loop for `buildSharedLocalModel` (mutates only
    `bad` and `usedNomOverride`, eliminating 100+ nested `Prod` allocations per node). -/
private def sharedStep8Hygiene (t : Table) (sctx : CoupledSearchCtx) (curM : Nat)
    (labels : Array (Std.HashSet Nat)) (labelList : Array (Array Nat))
    (out : Array (Array LocalEdge)) (inn : Array (Array (Nat × Nat)))
    (loops : Array (Std.HashSet Nat)) (hasNom : Array Bool)
    (satToLoc : Std.HashMap Nat Nat) (allowCritNoms : Bool)
    (bad0 : Array Bool) : Array Bool × Std.HashMap Nat Nat := Id.run do
  let mut bad := bad0
  let mut usedNomOverride : Std.HashMap Nat Nat := {}
  for u in [0:curM] do
    if bad.getD u true then continue
    let lab := labels[u]!
    let ll := labelList[u]!
    for j in ll do
      match t.nodes.getD j .top with
      | .disj l r =>
        if !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
          bad := bad.set! u true; break
      | .some ρ f =>
        let sat := ((loops[u]!).contains ρ && lab.contains f) ||
          (out[u]!).any fun e =>
            (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
            (match e.target with
             | .localNode u' => !bad.getD u' true && (labels.getD u' {}).contains f
             | .satNode v => (sctx.st.labels.getD v {}).contains f)
        if !sat then
          bad := bad.set! u true; break
      | .min cnt ρ f =>
        if cnt ≥ 1 then
          let nSat := sctx.st.rep.size
          let keyNom := fun (e : LocalEdge) => match e.target with
            | .localNode u' =>
              ((labelList.getD u' #[]).foldl (init := (none : Option Nat)) fun best k =>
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
            let (tOk, tLab, tNom) := match e.target with
              | .localNode u' => (!bad.getD u' true, labels.getD u' {}, hasNom.getD u' false)
              | .satNode v => (true, sctx.st.labels.getD v {}, sctx.ctx.stHasNom.getD v false)
            tOk && !tNom && (sctx.ix.superRoles.getD e.role #[]).contains ρ && tLab.contains f)
            (out[u]!).toList).foldl (fun acc e => acc + e.count) 0
          let haveNom := (collectMinNomWitnesses [] keyNom (fun e =>
            let (tOk, tLab, tNom) := match e.target with
              | .localNode u' => (!bad.getD u' true, labels.getD u' {}, hasNom.getD u' false)
              | .satNode v => (true, sctx.st.labels.getD v {}, sctx.ctx.stHasNom.getD v false)
            tOk && tNom && (sctx.ix.superRoles.getD e.role #[]).contains ρ && tLab.contains f)
            (out[u]!).toList).length
          let sat :=
            (cnt == 1 && (loops[u]!).contains ρ && lab.contains f) ||
            (cnt == 1 && (out[u]!).any fun e =>
              (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
              (match e.target with
               | .localNode u' => !bad.getD u' true && (labels.getD u' {}).contains f
               | .satNode v => (sctx.st.labels.getD v {}).contains f)) ||
            (out[u]!).any (fun e => e.role == ρ && e.filler == f && e.count ≥ cnt) ||
            (haveNonNom + haveNom ≥ cnt)
          if !sat then bad := bad.set! u true; break
      | .max cnt sRole d =>
        let mut grps : Std.HashMap Nat Nat := {}
        for e in out[u]! do
          if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
            let tLab := match e.target with
              | .localNode u' => labels.getD u' {}
              | .satNode v => sctx.st.labels.getD v {}
            if tLab.contains d then
              grps := grps.alter e.group fun o => some (max e.count (o.getD 0))
        let selfC := if (loops[u]!).contains sRole && lab.contains d then 1 else 0
        let mc := grps.toArray.foldl (fun acc x => acc + x.2) selfC
        if mc > cnt then bad := bad.set! u true; break
        if hasNom.getD u false then
          if !namedMaxOk t sctx satToLoc bad out inn loops hasNom labelList[u]! u cnt sRole then
            bad := bad.set! u true; break
        if mc == cnt && !hasNom.getD u false then
          let invS := sctx.ix.inverse.getD sRole sRole
          for (rIn, pSrc) in inn[u]! do
            if !bad.getD pSrc true && (sctx.ix.superRoles.getD rIn #[]).contains invS then
              let pLab := labels[pSrc]!
              let okP := !pLab.contains d && match sctx.dualOf.getD d none with
                | some nd => pLab.contains nd | none => false
              if !okP then bad := bad.set! pSrc true
      | .atom (.nom _ true) =>
        if (sctx.diffIndByNom.getD j #[]).any (fun (jb, _) => lab.contains jb) then
          bad := bad.set! u true; break
        match sctx.st.nodeOf[j]? with
        | none => bad := bad.set! u true; break
        | some r =>
          if !sctx.satActive.getD r false then
            if allowCritNoms then
              match satToLoc[r]? with
              | some uR =>
                if bad.getD uR true then bad := bad.set! u true; break
                else if u != uR then
                  if !(ll.all (labels[uR]!).contains && (labelList[uR]!).all lab.contains) then
                    bad := bad.set! u true; break
              | none => bad := bad.set! u true; break
            else
              bad := bad.set! u true; break
          else
            let rLab := sctx.st.labels.getD r {}
            if !(sctx.st.labelList.getD r #[]).all lab.contains then
              bad := bad.set! u true; break
            let hasExtra := ll.any fun k => !rLab.contains k
            if hasExtra then
              if !sctx.ctx.stNomCanOverride.getD r false then
                bad := bad.set! u true; break
              match usedNomOverride[r]? with
              | some uPrev =>
                if uPrev != u &&
                   !(ll.all (labels[uPrev]!).contains && (labelList[uPrev]!).all lab.contains) then
                  bad := bad.set! u true; break
              | none =>
                usedNomOverride := usedNomOverride.insert r u
      | _ => pure ()
  return (bad, usedNomOverride)

/-- Prepare the full positive hub and 16 partitioned slice seed inputs when `m0 * unsupTBox > 2M`.
    Returns `some (gFull, sctxSlice, sliceSeeds)` so callers can build slices in parallel. -/
def buildHubSliceInputs (c : CoreTBox p) (sctx : CoupledSearchCtx) :
    Option (LocalGraph × CoupledSearchCtx × Array (Array Nat)) := Id.run do
  if sctx.hasAnyNom || sctx.ctx.unsupTBox.size ≤ 32 then return none
  let n := sctx.st.rep.size
  let mut m0 := 0
  for v in [0:n] do
    if sctx.crit.getD v false && !sctx.st.clashed.getD v false then m0 := m0 + 1
  if m0 == 0 || m0 * sctx.ctx.unsupTBox.size ≤ 2_000_000 then return none
  let some topJ := sctx.topId | return none
  let t := c.table
  let mut seenF : Std.HashSet Nat := {}
  let mut fillers : Array Nat := #[]
  for ds in sctx.unsupDuals do
    for nk in ds do
      if let .some _ f := t.nodes.getD nk .top then
        if !seenF.contains f && sctx.isPoolSafeFiller.getD f false then
          seenF := seenF.insert f
          fillers := fillers.push f
  if fillers.size ≤ 32 then return none
  let fullSeeds := #[topJ] ++ fillers
  let .sat gFull := searchSatCoupledOnce c sctx fullSeeds {} 400 | return none
  if gFull.rep.size > 4 || !gFull.nomOverrides.isEmpty then return none
  if fillers.size < 256 then
    return some (gFull, sctx, #[])
  let (st1, crit1) := graftStateWithNodeOf sctx.st sctx.crit gFull
  let ctx1 := buildLocalCertCtx c sctx.ix st1 crit1
  let sctxSlice : CoupledSearchCtx :=
    { buildCoupledSearchCtx c sctx.ix st1 crit1 ctx1 (some sctx.origNodeCount) (some sctx.origNodeOf) with
      maxLocalNodes := 16, noBatchPool := true }
  -- Build `#[topJ]` (all-RHS / zero-positive-filler hub, which refutes all positive classes for
  -- negated-filler queries in O(1)) plus `2 * numBits` binary bit-slices (≤ 24 slices for ≤ 4096
  -- fillers): any two distinct fillers differ in at least one bit, so for leaf negated-filler
  -- classes the matching slices in `sharedRefs` bulk-refute all non-subsumers in O(1).
  let mut numBits := 1
  while numBits < 12 && (1 <<< numBits) < fillers.size do
    numBits := numBits + 1
  let mut sliceSeeds : Array (Array Nat) := Array.mkEmpty (2 * numBits + 1)
  sliceSeeds := sliceSeeds.push #[topJ]
  for b in [0:numBits] do
    let mut s0 : Array Nat := #[topJ]
    let mut s1 : Array Nat := #[topJ]
    for i in [0:fillers.size] do
      if ((i >>> b) &&& 1) == 0 then s0 := s0.push fillers[i]!
      else s1 := s1.push fillers[i]!
    if s0.size > 1 then sliceSeeds := sliceSeeds.push s0
    if s1.size > 1 then sliceSeeds := sliceSeeds.push s1
  return some (gFull, sctxSlice, sliceSeeds)

/-- Build one partitioned slice hub against `sctxSlice` (with `gFull` temporarily grafted). -/
def buildOneHubSlice (c : CoreTBox p) (sctxSlice : CoupledSearchCtx) (seeds : Array Nat) :
    Option LocalGraph := Id.run do
  if seeds.isEmpty then return none
  let (u0, s0) := SatState.empty.allocNode c sctxSlice seeds[0]!
  let mut sInit := s0
  for i in [1:seeds.size] do
    sInit := sInit.addLabel c sctxSlice u0 seeds[i]!
  if sInit.clashed then return none
  let (rS, _) := searchSatAux c sctxSlice {} true 32 sInit 0
  match rS with
  | .sat gS => if gS.rep.size ≤ 4 && gS.nomOverrides.isEmpty then some gS else none
  | _ => none

/-- Combine `gFull` and any certified slice hubs into one `LocalGraph`, remapping edges that
    pointed to the temporarily-grafted `gFull` (`.satNode (n + u)`) back to `.localNode u`. -/
def packHubSlices (n : Nat) (gFull : LocalGraph) (slices : List (Option LocalGraph)) : LocalGraph := Id.run do
  let parts : Array LocalGraph := #[gFull] ++ (slices.filterMap id).toArray
  if parts.size == 1 then return gFull
  let mut rep : Array Nat := #[]
  let mut labels : Array (Std.HashSet Nat) := #[]
  let mut labelList : Array (Array Nat) := #[]
  let mut out : Array (Array LocalEdge) := #[]
  let mut loops : Array (Std.HashSet Nat) := #[]
  let mut pIdx := 0
  for gP in parts do
    let base := rep.size
    for u in [0:gP.rep.size] do
      rep := rep.push gP.rep[u]!
      labels := labels.push gP.labels[u]!
      labelList := labelList.push gP.labelList[u]!
      let es := (gP.out[u]!).map fun e => match e.target with
        | .localNode x => { e with target := .localNode (base + x) }
        | .satNode v =>
          if pIdx > 0 && v ≥ n then { e with target := .localNode (v - n) }
          else e
      out := out.push es
      loops := loops.push gP.loops[u]!
    pIdx := pIdx + 1
  return { rep, labels, labelList, out, loops }

/-- How many of `nodes` have a disjunction in their label with neither side in it. -/
private def countOpenDisj (t : Table) (st : State) (nodes : Array Nat) : Nat :=
  nodes.foldl (init := 0) fun cnt v =>
    let lab := st.labels.getD v {}
    if (st.labelList.getD v #[]).any fun j => match t.nodes.getD j .top with
      | .disj l r => !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r
      | _ => false then cnt + 1 else cnt

/-- Build one shared multi-root certified `LocalGraph` covering as many critical non-clashed
    saturation nodes as possible. `prefSeed` rotates disjunct selection so multiple shared
    models bulk-refute non-entailed disjuncts in O(1) per class. -/
def buildSharedLocalModel (c : CoreTBox p) (sctx : CoupledSearchCtx) (prefSeed : Nat := 0)
    (allowCritNoms : Bool := false) :
    Option LocalGraph := Id.run do
  let n := sctx.st.rep.size
  let t := c.table
  let mut critNodes : Array Nat := #[]
  let mut satToLoc : Std.HashMap Nat Nat := {}
  for v in [0:n] do
    if sctx.crit.getD v false && !sctx.st.clashed.getD v false then
      let u := critNodes.size
      critNodes := critNodes.push v
      satToLoc := satToLoc.insert v u
  let mut m0 := critNodes.size
  if m0 == 0 then return none
  if m0 * sctx.ctx.visByPair.size > 25_000_000 then return none
  if !allowCritNoms && m0 * sctx.ctx.unsupTBox.size > 2_000_000 then
    if prefSeed == 0 then
      if let some (gFull, sctxSlice, sliceSeeds) := buildHubSliceInputs c sctx then
        let slices := sliceSeeds.toList.map (buildOneHubSlice c sctxSlice)
        return some (packHubSlices n gFull slices)
    return none
  -- Seeds differ only in the sides they choose for open disjunctions. On a large graph with few of
  -- them, a further model would repeat the first one.
  if prefSeed != 0 && !allowCritNoms && m0 > 8000 && sctx.ctx.auto?.isSome &&
      2 * countOpenDisj t sctx.st critNodes < m0 then return none
  let maxNodes := m0 + max 16384 (min m0 32768)
  -- Precompute which roles have an inverse (or superrole of inverse) participating in a role
  -- chain (`affSet`), so incoming edges on those roles are isolated by `(invR + 1, seedArr)`
  -- instead of polluting primary class roots `< m0` or shared materialized `.satNode` hubs.
  let roleInvHitsAff : Array Bool :=
    if allowCritNoms || sctx.ctx.auto?.isNone then Array.replicate t.roles.size false
    else (Array.range t.roles.size).map fun ρ =>
      let invR := sctx.ix.inverse.getD ρ ρ
      (sctx.ix.superRoles.getD invR #[]).any sctx.ctx.affSet.contains
  -- Index `unsupTBox` by a supported positive sub-conjunct of `lhs` so Step 5 is O(1) per node
  -- instead of scanning all of `unsupTBox` for every node. Also record which `rhs` concepts
  -- force a positive nominal (via saturation closure or told subsumers), so Step 5 prefers
  -- refuting `lhs` via an existential dual over collapsing every node onto a single nominal.
  let (unsupByKey, unsupKeyless, rhsImpliesNom) :
      Std.HashMap Nat (Array (Nat × Nat)) × Array (Nat × Nat) × Std.HashSet Nat :=
    if sctx.ctx.unsupTBox.isEmpty then ({}, #[], {})
    else Id.run do
      let mut byKey : Std.HashMap Nat (Array (Nat × Nat)) := {}
      let mut keyless : Array (Nat × Nat) := #[]
      let mut rNom : Std.HashSet Nat := {}
      for (lhs, rhs) in sctx.ctx.unsupTBox do
        match unsupConjKeyShared t sctx.isUnsupArr (t.nodes.size + 1) lhs with
        | some key => byKey := byKey.alter key (fun o => some ((o.getD #[]).push (lhs, rhs)))
        | none => keyless := keyless.push (lhs, rhs)
        if !rNom.contains rhs then
          let isNom := fun k => match t.nodes.getD k .top with
            | .atom (.nom _ true) => true | _ => false
          let forcesNom := isNom rhs ||
            (sctx.ctx.toldMap.getD rhs #[]).any isNom ||
            match sctx.st.nodeOf[rhs]? with
            | some vr => (sctx.st.labelList.getD vr #[]).any isNom
            | none => false
          if forcesNom then rNom := rNom.insert rhs
      return (byKey, keyless, rNom)

  -- Initialize arrays with copy-on-write sharing from `st`
  let mut rep : Array Nat := Array.mkEmpty m0
  let mut labels : Array (Std.HashSet Nat) := Array.mkEmpty m0
  let mut labelList : Array (Array Nat) := Array.mkEmpty m0
  let mut out : Array (Array LocalEdge) := Array.mkEmpty m0
  let mut inn : Array (Array (Nat × Nat)) := Array.replicate m0 #[]
  let mut loops : Array (Std.HashSet Nat) := Array.mkEmpty m0
  let mut bad : Array Bool := Array.replicate m0 false
  let mut hasNom : Array Bool := Array.replicate m0 false
  let mut affAlls : Array (Array (Nat × Nat)) := Array.replicate m0 #[]
  let mut unsupClean : Array Bool := Array.replicate m0 false
  let mut nextGroup : Array Nat := Array.mkEmpty m0
  let mut openDisjNodes : Array Nat := #[]
  let mut maxNodesArr : Array Nat := #[]
  let mut dataNodes : Array Nat := #[]
  let mut hasMaxNode : Std.HashSet Nat := {}
  let mut hasDataNode : Std.HashSet Nat := {}
  let mut queue : Array (Nat × Nat) := #[]
  let mut newExists : Array (Nat × Nat × Nat × Nat) := #[]

  -- Helper: check whether keeping/adding a graft edge `(u, ρ, f, cnt, .satNode v)` is safe
  -- using pre-extracted `(uAlls, uMaxes, uExistFillers)` for `u`.
  let canGraftSatWith := fun (labU : Std.HashSet Nat) (uAlls uMaxes : Array (Nat × Nat))
      (uExistFillers : Array Nat) (ρ f cnt v : Nat) => Id.run do
    if !sctx.satActive.getD v false || sctx.ctx.stPredSet.contains v then return (false, (#[] : Array Nat))
    let vLab := sctx.st.labels.getD v {}
    let vHasNom := sctx.ctx.stHasNom.getD v false
    if !vLab.contains f || (vHasNom && cnt > 1) || edgeHasCharClash sctx ρ vHasNom then
      return (false, #[])
    let sup := sctx.ix.superRoles.getD ρ #[]
    let invR := sctx.ix.inverse.getD ρ ρ
    let invSups := sctx.ix.superRoles.getD invR #[]
    for (ρ', g') in uAlls do
      if sup.contains ρ' && !vLab.contains g' then return (false, #[])
      if sctx.ctx.affSet.contains ρ' then
        if let some auto := sctx.ctx.auto? then
          let q0 := auto.init.getD ρ' 0
          let cv := sctx.ctx.stCanonArr.getD v v
          if let some q' := (auto.step.getD q0 {})[ρ]? then
            if !(sctx.ctx.visByPair.getD (ρ', g') {}).contains (cv, q') then
              return (false, #[])
    for (sRole, d) in uMaxes do
      if sup.contains sRole then
        let dec := vLab.contains d || match sctx.dualOf.getD d none with
          | some nd => vLab.contains nd | none => false
        if !dec then return (false, #[])
    for r in invSups do
      if !sctx.ctx.affSet.contains r then
        let exR := sctx.ctx.existByRole.getD r #[]
        if !exR.isEmpty then
          if uExistFillers.size < exR.size then
            for ff in uExistFillers do
              for kk in sctx.existByRoleFiller.getD (r, ff) #[] do
                if !vLab.contains kk then return (false, #[])
          else
            for (ff, kk) in exR do
              if labU.contains ff && !vLab.contains kk then return (false, #[])
    if vHasNom then
      for j in sctx.st.labelList.getD v #[] do
        if let .max _ sRole _ := t.nodes.getD j .top then
          if invSups.contains sRole then return (false, #[])
    let mut backNeed : Array Nat := #[]
    let backMap := sctx.satBackAlls.getD v {}
    if !backMap.isEmpty then
      for r in invSups do
        for g' in backMap.getD r #[] do
          if !labU.contains g' then backNeed := backNeed.push g'
    for (sRole, d) in sctx.ctx.tightList.getD v #[] do
      if sup.contains (sctx.ix.inverse.getD sRole sRole) then
        if labU.contains d then return (false, #[])
        match sctx.dualOf.getD d none with
        | some nd => if !labU.contains nd then backNeed := backNeed.push nd
        | none => return (false, #[])
    return (true, backNeed)

  -- Helper: check whether keeping/adding a graft edge `(u, ρ, f, cnt, .satNode v)` is safe.
  let canGraftSat := fun (labU : Std.HashSet Nat) (llU : Array Nat) (ρ f cnt v : Nat) => Id.run do
    if !sctx.satActive.getD v false || sctx.ctx.stPredSet.contains v then return (false, (#[] : Array Nat))
    let vLab := sctx.st.labels.getD v {}
    let vHasNom := sctx.ctx.stHasNom.getD v false
    if !vLab.contains f || (vHasNom && cnt > 1) || edgeHasCharClash sctx ρ vHasNom then
      return (false, #[])
    let mut uAlls : Array (Nat × Nat) := #[]
    let mut uMaxes : Array (Nat × Nat) := #[]
    let mut uExistFillers : Array Nat := #[]
    for j in llU do
      match t.nodes.getD j .top with
      | .all ρ' g' => uAlls := uAlls.push (ρ', g')
      | .max _ sRole d => uMaxes := uMaxes.push (sRole, d)
      | _ => pure ()
      if sctx.hasExistFiller.getD j false then
        uExistFillers := uExistFillers.push j
    canGraftSatWith labU uAlls uMaxes uExistFillers ρ f cnt v

  for u in [0:m0] do
    let v := critNodes[u]!
    let mut lab := sctx.st.labels.getD v {}
    let mut ll := sctx.st.labelList.getD v #[]
    let lo := sctx.st.loops.getD v {}
    rep := rep.push (sctx.st.rep.getD v 0)
    let edgesSt := sctx.st.out.getD v #[]
    let mut locEdges : Array LocalEdge := Array.mkEmpty edgesSt.size
    let mut maxGrp := 0
    let mut uCacheReady := false
    let mut uAlls : Array (Nat × Nat) := #[]
    let mut uMaxes : Array (Nat × Nat) := #[]
    let mut uExistFillers : Array Nat := #[]
    for e in edgesSt do
      if e.group + 1 > maxGrp then maxGrp := e.group + 1
      let isolateInv := !sctx.ctx.stHasNom.getD e.target false && roleInvHitsAff.getD e.role false
      if isolateInv then
        newExists := newExists.push (u, e.role, e.filler, e.count)
      else match satToLoc[e.target]? with
      | some u' =>
        locEdges := locEdges.push {
          role := e.role, filler := e.filler, target := .localNode u',
          count := e.count, group := e.group
        }
      | none =>
        if !uCacheReady then
          for j in ll do
            match t.nodes.getD j .top with
            | .all ρ' g' => uAlls := uAlls.push (ρ', g')
            | .max _ sRole d => uMaxes := uMaxes.push (sRole, d)
            | _ => pure ()
            if sctx.hasExistFiller.getD j false then
              uExistFillers := uExistFillers.push j
          uCacheReady := true
        let (okG, backNeed) := canGraftSatWith lab uAlls uMaxes uExistFillers e.role e.filler e.count e.target
        if okG then
          locEdges := locEdges.push {
            role := e.role, filler := e.filler, target := .satNode e.target,
            count := e.count, group := e.group
          }
          for g' in backNeed do
            if !lab.contains g' then
              lab := lab.insert g'; ll := ll.push g'; queue := queue.push (u, g')
              match t.nodes.getD g' .top with
              | .all ρ' g2 => uAlls := uAlls.push (ρ', g2)
              | .max _ sRole d => uMaxes := uMaxes.push (sRole, d)
              | _ => pure ()
              if sctx.hasExistFiller.getD g' false then
                uExistFillers := uExistFillers.push g'
        else
          newExists := newExists.push (u, e.role, e.filler, e.count)
    labels := labels.push lab
    labelList := labelList.push ll
    loops := loops.push lo
    out := out.push locEdges
    nextGroup := nextGroup.push maxGrp
    let mut hasOpenDisj := false
    let mut affU : Array (Nat × Nat) := #[]
    for j in ll do
      if sctx.isAffAllArr.getD j false then
        if let .all ρ' g' := t.nodes.getD j .top then
          affU := affU.push (ρ', g')
      if sctx.isDataId.getD j false && !hasDataNode.contains u then
        hasDataNode := hasDataNode.insert u
        dataNodes := dataNodes.push u
      match t.nodes.getD j .top with
      | .disj l r =>
        if !hasOpenDisj &&
           !labeledAlternative t lab t.nodes.size l && !labeledAlternative t lab t.nodes.size r then
          hasOpenDisj := true
      | .max .. =>
        if !hasMaxNode.contains u then
          hasMaxNode := hasMaxNode.insert u
          maxNodesArr := maxNodesArr.push u
      | .atom (.nom _ true) =>
        hasNom := hasNom.set! u true
        queue := queue.push (u, j)
      | _ => pure ()
    if !affU.isEmpty then affAlls := affAlls.set! u affU
    if hasOpenDisj then openDisjNodes := openDisjNodes.push u

  for u in [0:m0] do
    for e in out[u]! do
      if let .localNode u' := e.target then
        if u' < inn.size then
          inn := inn.modify u' (·.push (e.role, u))

  -- Worklists & tracking for incremental propagation
  let mut qHead : Nat := 0
  let mut eHead : Nat := 0
  let mut nomClaimedBy : Std.HashMap Nat Nat := {}  -- satNomNode r ↦ claiming local u
  let mut disjLeavesCache : Std.HashMap Nat (Array Nat) := {}
  let mut seedToNode : Std.HashMap (Nat × Array Nat) Nat := {}

  let checkLabelClash := fun (lab : Std.HashSet Nat) (j : Nat) =>
    (match c.concept j with | .bottom => true | _ => false) ||
    (match sctx.dualOf.getD j none with | some nj => lab.contains nj | none => false) ||
    (match sctx.st.nodeOf[j]? with
      | some v => v < sctx.st.rep.size && sctx.st.clashed.getD v false
      | none => false)

  let canSafelyAddLeaf := fun (u : Nat) (lab : Std.HashSet Nat) (ll : Array Nat) (d : Nat)
      (claimed : Std.HashMap Nat Nat) => Id.run do
    if checkLabelClash lab d then return false
    if let .atom (.nom _ true) := t.nodes.getD d .top then
      match sctx.st.nodeOf[d]? with
      | none => return false
      | some r =>
        for (jb, _) in sctx.diffIndByNom.getD d #[] do
          if lab.contains jb then return false
        if !sctx.satActive.getD r false then
          if !allowCritNoms || !satToLoc.contains r then return false
        else
          let rLab := sctx.st.labels.getD r {}
          let hasExtra := ll.any fun k => !rLab.contains k
          if hasExtra then
            if !sctx.ctx.stNomCanOverride.getD r false then return false
            match claimed[r]? with
            | some uPrev => if uPrev != u then return false
            | none => pure ()
    if let some vd := sctx.st.nodeOf[d]? then
      if vd < sctx.st.rep.size then
        for k in sctx.st.labelList.getD vd #[] do
          if checkLabelClash lab k then return false
    return true

  -- Resolve open disjunctions, deterministic propagation, new existentials, `.max`, `unsupTBox`, chains
  let mut step6Dirty := true
  let mut step6aEdgeDirty := true
  let mut step6aNewAlls : Std.HashSet Nat := {}
  let mut repairedBad : Array Bool := Array.replicate m0 false
  let maxRounds := 24
  for _round in [0:maxRounds] do
    let mut changed := false

    -- 1. Resolve open disjunctions on `openDisjNodes` (skip on last rounds so queue drains!)
    if _round + 2 < maxRounds then
      let curDisj := openDisjNodes
      openDisjNodes := #[]
      for u in curDisj do
        if bad.getD u true then continue
        let mut madeChoice := false
        let lenU := (labelList[u]!).size
        for idx in [0:lenU] do
          if bad.getD u true then break
          let j := (labelList[u]!)[idx]!
          if let .disj l r := t.nodes.getD j .top then
            if !labeledAlternative t (labels[u]!) t.nodes.size l &&
               !labeledAlternative t (labels[u]!) t.nodes.size r then
              let leaves ← match disjLeavesCache[j]? with
                | some arr => pure arr
                | none =>
                  let arr := flattenDisjLeaves t (t.nodes.size + 1) j
                  disjLeavesCache := disjLeavesCache.insert j arr
                  pure arr
              let kLen := leaves.size
              if kLen == 0 then
                bad := bad.set! u true
                break
              let start := prefSeed % kLen
              let mut picked? : Option Nat := none
              for off in [0:kLen] do
                let cand := leaves[(start + off) % kLen]!
                if canSafelyAddLeaf u (labels[u]!) (labelList.getD u #[]) cand nomClaimedBy then
                  picked? := some cand
                  break
              match picked? with
              | some d =>
                if !(labels[u]!).contains d then
                  labels := labels.modify u (·.insert d)
                  labelList := labelList.modify u (·.push d)
                  if let .atom (.nom _ true) := t.nodes.getD d .top then
                    hasNom := hasNom.set! u true
                    if let some r := sctx.st.nodeOf[d]? then
                      let rLab := sctx.st.labels.getD r {}
                      if (labelList[u]!).any (fun k => !rLab.contains k) then
                        nomClaimedBy := nomClaimedBy.insert r u
                  queue := queue.push (u, d)
                  madeChoice := true
                  changed := true
              | none =>
                bad := bad.set! u true
                break
        if madeChoice && !bad.getD u true then
          openDisjNodes := openDisjNodes.push u

    -- 2. Deterministic worklist propagation
    while qHead < queue.size do
      let (u, j) := queue[qHead]!
      qHead := qHead + 1
      if u ≥ rep.size || bad.getD u true then continue
      unsupClean := unsupClean.set! u false
      if sctx.isAffAllArr.getD j false then
        if let .all ρ' g' := t.nodes.getD j .top then
          affAlls := affAlls.modify u (·.push (ρ', g'))
          step6Dirty := true
          if !step6aEdgeDirty then
            step6aNewAlls := step6aNewAlls.insert (ρ' * sctx.ctx.visNodeStrideG + g')
      if !(sctx.ctx.accStatesForFiller.getD j #[]).isEmpty then
        step6Dirty := true

      -- Helper to push label `(u', k)` inline
      let mut pendingAdds : Array (Nat × Nat) := #[]

      -- 2a. Saturation transfer from `st.nodeOf[j]` (every `(u, j)` in `queue` is already unique via `labels[u]`)
      if let some v := sctx.st.nodeOf[j]? then
        if v < sctx.st.rep.size then
          if sctx.st.clashed.getD v false then
            bad := bad.set! u true
            continue
          for k in sctx.st.labelList.getD v #[] do
            if !(labels[u]!).contains k then pendingAdds := pendingAdds.push (u, k)

      -- 2b. Concept structural rules
      match t.nodes.getD j .top with
      | .conj l r =>
        pendingAdds := pendingAdds.push (u, l) |>.push (u, r)
      | .disj l r =>
        if !labeledAlternative t (labels[u]!) t.nodes.size l &&
           !labeledAlternative t (labels[u]!) t.nodes.size r then
          openDisjNodes := openDisjNodes.push u
      | .some ρ f =>
        newExists := newExists.push (u, ρ, f, 1)
      | .min cnt ρ f =>
        if cnt ≥ 1 then newExists := newExists.push (u, ρ, f, cnt)
      | .max .. =>
        if !hasMaxNode.contains u then
          hasMaxNode := hasMaxNode.insert u
          maxNodesArr := maxNodesArr.push u
      | .all ρ' g' =>
        if (loops[u]!).contains ρ' then
          pendingAdds := pendingAdds.push (u, g')
        let mut detachSat := false
        for e in out[u]! do
          if (sctx.ix.superRoles.getD e.role #[]).contains ρ' then
            match e.target with
            | .localNode u' =>
              if u' < rep.size && !bad.getD u' true then
                pendingAdds := pendingAdds.push (u', g')
            | .satNode v =>
              if !(sctx.st.labels.getD v {}).contains g' then
                detachSat := true
        if detachSat then
          if _round + 3 < maxRounds then
            let mut keptEs : Array LocalEdge := Array.mkEmpty (out[u]!).size
            for e in out[u]! do
              match e.target with
              | .satNode v =>
                if (sctx.ix.superRoles.getD e.role #[]).contains ρ' &&
                   !(sctx.st.labels.getD v {}).contains g' then
                  newExists := newExists.push (u, e.role, e.filler, e.count)
                else keptEs := keptEs.push e
              | .localNode _ => keptEs := keptEs.push e
            out := out.set! u keptEs
            changed := true; step6Dirty := true; step6aEdgeDirty := true
          else
            bad := bad.set! u true
        for (rIn, pSrc) in inn[u]! do
          if (sctx.ix.superRoles.getD (sctx.ix.inverse.getD rIn rIn) #[]).contains ρ' then
            if pSrc < rep.size && !bad.getD pSrc true then
              pendingAdds := pendingAdds.push (pSrc, g')
      | .atom (.self r true) =>
        if let some ρ := t.lookupRole r then
          let mut todo : Array Nat := #[ρ]
          let mut th := 0
          while th < todo.size && !bad.getD u true do
            let rLoop := todo[th]!
            th := th + 1
            if (loops[u]!).contains rLoop then continue
            if sctx.irrefByRole.contains rLoop || sctx.asymByRole.contains rLoop ||
               (sctx.disjByRole.getD rLoop #[]).any (fun (o, _, _) => (loops[u]!).contains o) then
              bad := bad.set! u true
              break
            loops := loops.modify u (·.insert rLoop)
            step6Dirty := true
            step6aEdgeDirty := true
            for sup in sctx.ix.superRoles.getD rLoop #[] do
              if !(loops[u]!).contains sup then todo := todo.push sup
            let invL := sctx.ix.inverse.getD rLoop rLoop
            if !(loops[u]!).contains invL then todo := todo.push invL
            for k in sctx.ctx.selfByRole.getD rLoop #[] do
              pendingAdds := pendingAdds.push (u, k)
            let llLoop := labelList[u]!
            let labLoop := labels[u]!
            for supR in sctx.ix.superRoles.getD rLoop #[] do
              let exR := sctx.ctx.existByRole.getD supR #[]
              if !exR.isEmpty then
                if llLoop.size < exR.size then
                  for f in llLoop do
                    if sctx.hasExistFiller.getD f false then
                      for k in sctx.existByRoleFiller.getD (supR, f) #[] do
                        pendingAdds := pendingAdds.push (u, k)
                else
                  for (f, k) in exR do
                    if labLoop.contains f then pendingAdds := pendingAdds.push (u, k)
            for jj in labelList[u]! do
              if let .all ra ga := t.nodes.getD jj .top then
                if ra == rLoop then pendingAdds := pendingAdds.push (u, ga)
      | .atom (.self r false) =>
        if let some ρ := t.lookupRole r then
          if (loops[u]!).contains ρ then bad := bad.set! u true
      | .atom (.nom _ true) =>
        hasNom := hasNom.set! u true
        match sctx.st.nodeOf[j]? with
        | some r =>
          for (jb, _) in sctx.diffIndByNom.getD j #[] do
            if (labels[u]!).contains jb then bad := bad.set! u true
          if !sctx.satActive.getD r false then
            if allowCritNoms then
              match satToLoc[r]? with
              | some uR =>
                if uR < rep.size && !bad.getD uR true then
                  if u != uR then
                    for k in labelList[uR]! do
                      pendingAdds := pendingAdds.push (u, k)
                    for k in labelList[u]! do
                      pendingAdds := pendingAdds.push (uR, k)
                    for ρ in loops[uR]! do
                      if !(loops[u]!).contains ρ then loops := loops.modify u (·.insert ρ); step6Dirty := true; step6aEdgeDirty := true
                    for ρ in loops[u]! do
                      if !(loops[uR]!).contains ρ then loops := loops.modify uR (·.insert ρ); step6Dirty := true; step6aEdgeDirty := true
                else bad := bad.set! u true
              | none => bad := bad.set! u true
            else
              bad := bad.set! u true
          else
            for k in sctx.st.labelList.getD r #[] do
              pendingAdds := pendingAdds.push (u, k)
            for ρ in sctx.st.loops.getD r {} do
              if !(loops[u]!).contains ρ then
                loops := loops.modify u (·.insert ρ)
                step6Dirty := true
                step6aEdgeDirty := true
        | none => bad := bad.set! u true
      | _ => pure ()
      if allowCritNoms && !bad.getD u true && hasNom.getD u false then
        for jn in labelList[u]! do
          if let .atom (.nom _ true) := t.nodes.getD jn .top then
            if let some r := sctx.st.nodeOf[jn]? then
              if !sctx.satActive.getD r false then
                if let some uR := satToLoc[r]? then
                  if uR != u && uR < rep.size && !bad.getD uR true && !(labels[uR]!).contains j then
                    pendingAdds := pendingAdds.push (uR, j)

      if bad.getD u true then continue

      -- 2c. TBox told / conj / disj triggers
      for rhs in sctx.ctx.toldMap.getD j #[] do
        pendingAdds := pendingAdds.push (u, rhs)
      for (r, k) in sctx.ctx.conjByL.getD j #[] do
        if (labels[u]!).contains r then pendingAdds := pendingAdds.push (u, k)
      for (l, k) in sctx.conjByR.getD j #[] do
        if (labels[u]!).contains l then pendingAdds := pendingAdds.push (u, k)
      for k in sctx.ctx.disjByArg.getD j #[] do
        pendingAdds := pendingAdds.push (u, k)

      -- 2d. Loop existentials & incoming/outgoing `tboxExist` (O(1) via `hasExistFiller` + `existByRoleFiller`)
      if sctx.hasExistFiller.getD j false then
        let loU := loops[u]!
        if !loU.isEmpty then
          for ρ in loU do
            for supR in sctx.ix.superRoles.getD ρ #[] do
              for k in sctx.existByRoleFiller.getD (supR, j) #[] do
                pendingAdds := pendingAdds.push (u, k)
        for (rIn, pSrc) in inn[u]! do
          if pSrc < rep.size && !bad.getD pSrc true then
            for supR in sctx.ix.superRoles.getD rIn #[] do
              for k in sctx.existByRoleFiller.getD (supR, j) #[] do
                pendingAdds := pendingAdds.push (pSrc, k)
        for e in out[u]! do
          let invE := sctx.ix.inverse.getD e.role e.role
          for r in sctx.ix.superRoles.getD invE #[] do
            if !sctx.ctx.affSet.contains r then
              for k in sctx.existByRoleFiller.getD (r, j) #[] do
                match e.target with
                | .localNode u' =>
                  if u' < rep.size && !bad.getD u' true then
                    pendingAdds := pendingAdds.push (u', k)
                | .satNode v =>
                  if !(sctx.st.labels.getD v {}).contains k then
                    bad := bad.set! u true

      -- 2e. Positive data antecedents
      if sctx.isDataId.getD j false then
        if !hasDataNode.contains u then
          hasDataNode := hasDataNode.insert u
          dataNodes := dataNodes.push u
        if let some low := sctx.dataLowerArr.getD j none then
          for k in sctx.ctx.dataAnte do
            if !(labels[u]!).contains k then
              if dataForces p low (c.concept k) then
                pendingAdds := pendingAdds.push (u, k)

      -- Flush `pendingAdds`
      for (uTgt, kAdd) in pendingAdds do
        if uTgt ≥ rep.size || bad.getD uTgt true then continue
        if (labels[uTgt]!).contains kAdd then continue
        if checkLabelClash (labels[uTgt]!) kAdd then
          bad := bad.set! uTgt true
        else
          labels := labels.modify uTgt (·.insert kAdd)
          labelList := labelList.modify uTgt (·.push kAdd)
          if sctx.isDataId.getD kAdd false && !hasDataNode.contains uTgt then
            hasDataNode := hasDataNode.insert uTgt
            dataNodes := dataNodes.push uTgt
          if let .atom (.nom _ true) := t.nodes.getD kAdd .top then
            hasNom := hasNom.set! uTgt true
          queue := queue.push (uTgt, kAdd)
          changed := true

    -- An ABox model must keep every critical individual, and a `bad` node never recovers. Neither
    -- does an individual whose `≤` label still fails Step 8 after Step 4 of the first round.
    if allowCritNoms && (List.range m0).any (fun u => hasNom.getD u false &&
        (bad.getD u false || (_round > 0 && (labelList[u]!).any fun j =>
          match t.nodes.getD j .top with
          | .max cnt s _ => !namedMaxOk t sctx satToLoc bad out inn loops hasNom labelList[u]! u cnt s
          | _ => false))) then
      return none

    -- 2.9. Detach edges pointing to newly-`bad` local nodes and re-queue affected existentials
    --      so a handful of clashed/unsat nodes do not domino-kill the entire shared model!
    if _round + 3 < maxRounds then
      while repairedBad.size < rep.size do repairedBad := repairedBad.push false
      let mut newlyBad : Array Nat := #[]
      for u in [0:rep.size] do
        if bad.getD u false && !repairedBad.getD u true then
          repairedBad := repairedBad.set! u true
          newlyBad := newlyBad.push u
      if !newlyBad.isEmpty then
        let mut touchedSrcs : Std.HashSet Nat := {}
        let mut srcList : Array Nat := #[]
        for uBad in newlyBad do
          for (_, pSrc) in inn[uBad]! do
            if pSrc < rep.size && !bad.getD pSrc true && !touchedSrcs.contains pSrc then
              touchedSrcs := touchedSrcs.insert pSrc
              srcList := srcList.push pSrc
          inn := inn.set! uBad #[]
        for u in srcList do
          let oldEs := out[u]!
          let newEs := oldEs.filter fun e => match e.target with
            | .localNode u' => !bad.getD u' true
            | .satNode _ => true
          if newEs.size < oldEs.size then
            out := out.set! u newEs
            changed := true
            step6Dirty := true
            step6aEdgeDirty := true
            for j in labelList[u]! do
              match t.nodes.getD j .top with
              | .some ρ f => newExists := newExists.push (u, ρ, f, 1)
              | .min cnt ρ f => if cnt ≥ 1 then newExists := newExists.push (u, ρ, f, cnt)
              | _ => pure ()

    -- 3. Witness any newly added existentials (skip on final drain rounds)
    if _round + 2 < maxRounds then
      while eHead < newExists.size do
      let (u, ρ, f, cnt) := newExists[eHead]!
      eHead := eHead + 1
      if u ≥ rep.size || bad.getD u true then continue
      let alreadySat : Bool := Id.run do
        let labU := labels[u]!
        let loU := loops[u]!
        let edgesU := out[u]!
        return (cnt == 1 && loU.contains ρ && labU.contains f) ||
          (cnt == 1 && edgesU.any fun e =>
            (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
            (match e.target with
             | .localNode u' => !bad.getD u' true && (labels.getD u' {}).contains f
             | .satNode v => (sctx.st.labels.getD v {}).contains f)) ||
          edgesU.any (fun e => e.role == ρ && e.filler == f && e.count ≥ cnt &&
            (match e.target with | .localNode u' => !bad.getD u' true | .satNode _ => true)) ||
          ((collectMinWitnesses [] (fun e =>
            let (tOk, tLab, tNom) := match e.target with
              | .localNode u' => (!bad.getD u' true, labels.getD u' {}, hasNom.getD u' false)
              | .satNode v => (true, sctx.st.labels.getD v {}, sctx.ctx.stHasNom.getD v false)
            tOk && !tNom && (sctx.ix.superRoles.getD e.role #[]).contains ρ && tLab.contains f)
            edgesU.toList).foldl (fun acc e => acc + e.count) 0 ≥ cnt)
      if alreadySat then continue

      let sup := sctx.ix.superRoles.getD ρ #[]
      let invR := sctx.ix.inverse.getD ρ ρ
      let invSups := sctx.ix.superRoles.getD invR #[]
      let mut added := false

      -- Try Strategy A: `.satNode v` graft (skip non-nominal `.satNode` when `roleInvHitsAff[ρ]`
      -- so Step 6 materialization never merges opposite-direction chain roles onto one shared node).
      let invHitsAff := roleInvHitsAff.getD ρ false
      if !sctx.ctx.hasNonSimpleChar then
        if let some v := sctx.st.nodeOf[f]? then
          if !invHitsAff || sctx.ctx.stHasNom.getD v false then
           let (okG, backNeed) := canGraftSat (labels[u]!) (labelList[u]!) ρ f cnt v
           if okG then
            let vLab := sctx.st.labels.getD v {}
            let grp := nextGroup[u]!
            nextGroup := nextGroup.set! u (grp + 1)
            out := out.modify u (·.push { role := ρ, filler := f, target := .satNode v, count := cnt, group := grp })
            for g' in backNeed do
              if !bad.getD u true && !(labels[u]!).contains g' then
                if checkLabelClash (labels[u]!) g' then bad := bad.set! u true
                else
                  labels := labels.modify u (·.insert g')
                  labelList := labelList.modify u (·.push g')
                  queue := queue.push (u, g')
            let vLL := sctx.st.labelList.getD v #[]
            for r in sup do
              let exR := sctx.ctx.existByRole.getD r #[]
              if !exR.isEmpty then
                if vLL.size < exR.size then
                  for ff in vLL do
                    if sctx.hasExistFiller.getD ff false then
                      for kk in sctx.existByRoleFiller.getD (r, ff) #[] do
                        if !bad.getD u true && !(labels[u]!).contains kk then
                          if checkLabelClash (labels[u]!) kk then bad := bad.set! u true
                          else
                            labels := labels.modify u (·.insert kk)
                            labelList := labelList.modify u (·.push kk)
                            queue := queue.push (u, kk)
                else
                  for (ff, kk) in exR do
                    if vLab.contains ff && !bad.getD u true && !(labels[u]!).contains kk then
                      if checkLabelClash (labels[u]!) kk then bad := bad.set! u true
                      else
                        labels := labels.modify u (·.insert kk)
                        labelList := labelList.modify u (·.push kk)
                        queue := queue.push (u, kk)
            added := true
            changed := true
            step6Dirty := true
            step6aEdgeDirty := true

      -- Try Strategy B: reuse existing `.localNode uf` from `satToLoc`.
      -- Skip when `invHitsAff` so incoming chain-role edges never pollute primary class roots `< m0`.
      if !added && !invHitsAff && !sctx.ctx.hasNonSimpleChar then
        if let some vf := sctx.st.nodeOf[f]? then
          if let some uf := satToLoc[vf]? then
            if uf < rep.size && !bad.getD uf true then
              let ufLab := labels[uf]!
              let ufHasNom := hasNom.getD uf false
              if ufLab.contains f && (!ufHasNom || cnt ≤ 1) && !edgeHasCharClash sctx ρ ufHasNom then
                let mut ok := true
                for j in labelList[u]! do
                  match t.nodes.getD j .top with
                  | .all ρ' g' =>
                    if sup.contains ρ' && !ufLab.contains g' then ok := false; break
                  | .max _ sRole d =>
                    if sup.contains sRole then
                      let dec := ufLab.contains d || match sctx.dualOf.getD d none with
                        | some nd => ufLab.contains nd | none => false
                      if !dec then ok := false; break
                  | _ => pure ()
                if ok then
                  let llU := labelList[u]!
                  for r in invSups do
                    if !ok then break
                    if !sctx.ctx.affSet.contains r then
                      let exR := sctx.ctx.existByRole.getD r #[]
                      if !exR.isEmpty then
                        if llU.size < exR.size then
                          for ff in llU do
                            if !ok then break
                            if sctx.hasExistFiller.getD ff false then
                              for kk in sctx.existByRoleFiller.getD (r, ff) #[] do
                                if !ufLab.contains kk then ok := false; break
                        else
                          for (ff, kk) in exR do
                            if (labels[u]!).contains ff && !ufLab.contains kk then ok := false; break
                if ok && hasMaxNode.contains uf then ok := false
                if ok then
                  let grp := nextGroup[u]!
                  nextGroup := nextGroup.set! u (grp + 1)
                  out := out.modify u (·.push { role := ρ, filler := f, target := .localNode uf, count := cnt, group := grp })
                  inn := inn.modify uf (·.push (ρ, u))
                  for j in labelList[uf]! do
                    if let .all ρ' g' := t.nodes.getD j .top then
                      if invSups.contains ρ' && !bad.getD u true && !(labels[u]!).contains g' then
                        if checkLabelClash (labels[u]!) g' then bad := bad.set! u true
                        else
                          labels := labels.modify u (·.insert g')
                          labelList := labelList.modify u (·.push g')
                          queue := queue.push (u, g')
                  let ufLL := labelList[uf]!
                  for r in sup do
                    let exR := sctx.ctx.existByRole.getD r #[]
                    if !exR.isEmpty then
                      if ufLL.size < exR.size then
                        for ff in ufLL do
                          if sctx.hasExistFiller.getD ff false then
                            for kk in sctx.existByRoleFiller.getD (r, ff) #[] do
                              if !bad.getD u true && !(labels[u]!).contains kk then
                                if checkLabelClash (labels[u]!) kk then bad := bad.set! u true
                                else
                                  labels := labels.modify u (·.insert kk)
                                  labelList := labelList.modify u (·.push kk)
                                  queue := queue.push (u, kk)
                      else
                        for (ff, kk) in exR do
                          if ufLab.contains ff && !bad.getD u true && !(labels[u]!).contains kk then
                            if checkLabelClash (labels[u]!) kk then bad := bad.set! u true
                            else
                              labels := labels.modify u (·.insert kk)
                              labelList := labelList.modify u (·.push kk)
                              queue := queue.push (u, kk)
                  added := true
                  changed := true
                  step6Dirty := true
                  step6aEdgeDirty := true

      -- Strategy C: deduplicate witness by sorted seed set, or allocate fresh local witness node
      if !added && !sctx.ctx.hasNonSimpleChar && !edgeHasCharClash sctx ρ false then
        let mut seedSet : Std.HashSet Nat := ({} : Std.HashSet Nat).insert f
        if let some topJ := sctx.topId then seedSet := seedSet.insert topJ
        for jj in labelList[u]! do
          if let .all ρ' g' := t.nodes.getD jj .top then
            if sup.contains ρ' then seedSet := seedSet.insert g'
        let llU := labelList[u]!
        for r in invSups do
          if !sctx.ctx.affSet.contains r then
            let exR := sctx.ctx.existByRole.getD r #[]
            if !exR.isEmpty then
              if llU.size < exR.size then
                for ff in llU do
                  if sctx.hasExistFiller.getD ff false then
                    for kk in sctx.existByRoleFiller.getD (r, ff) #[] do
                      seedSet := seedSet.insert kk
              else
                for (ff, kk) in exR do
                  if (labels[u]!).contains ff then seedSet := seedSet.insert kk
        let seedArr := seedSet.toArray.qsort (· < ·)
        let invBucket : Nat := if invHitsAff then invR + 1 else 0
        let seedKey := (invBucket, seedArr)
        let mut reused := false
        let mut seedKnownBad := false
        if let some uOld := seedToNode[seedKey]? then
          if uOld < rep.size && bad.getD uOld true then
            seedKnownBad := true
          let maxConflict := hasMaxNode.contains uOld && (labelList[uOld]!).any fun j =>
            match t.nodes.getD j .top with
            | .max _ sRole _ => invSups.contains sRole
            | _ => false
          if uOld < rep.size && !bad.getD uOld true && !maxConflict &&
             (!hasNom.getD uOld false || cnt ≤ 1) && !edgeHasCharClash sctx ρ (hasNom.getD uOld false) then
            let uOldLab := labels[uOld]!
            let mut okReuse := true
            for jj in labelList[u]! do
              match t.nodes.getD jj .top with
              | .max _ sRole d =>
                if sup.contains sRole then
                  let dec := uOldLab.contains d || match sctx.dualOf.getD d none with
                    | some nd => uOldLab.contains nd | none => false
                  if !dec then okReuse := false; break
              | _ => pure ()
            if okReuse then
              let grp := nextGroup[u]!
              nextGroup := nextGroup.set! u (grp + 1)
              out := out.modify u (·.push { role := ρ, filler := f, target := .localNode uOld, count := cnt, group := grp })
              inn := inn.modify uOld (·.push (ρ, u))
              for j in labelList[uOld]! do
                if let .all ρ' g' := t.nodes.getD j .top then
                  if invSups.contains ρ' && !bad.getD u true && !(labels[u]!).contains g' then
                    if checkLabelClash (labels[u]!) g' then bad := bad.set! u true
                    else
                      labels := labels.modify u (·.insert g')
                      labelList := labelList.modify u (·.push g')
                      queue := queue.push (u, g')
              let uOldLL := labelList[uOld]!
              for r in sup do
                let exR := sctx.ctx.existByRole.getD r #[]
                if !exR.isEmpty then
                  if uOldLL.size < exR.size then
                    for ff in uOldLL do
                      if sctx.hasExistFiller.getD ff false then
                        for kk in sctx.existByRoleFiller.getD (r, ff) #[] do
                          if !bad.getD u true && !(labels[u]!).contains kk then
                            if checkLabelClash (labels[u]!) kk then bad := bad.set! u true
                            else
                              labels := labels.modify u (·.insert kk)
                              labelList := labelList.modify u (·.push kk)
                              queue := queue.push (u, kk)
                  else
                    for (ff, kk) in exR do
                      if uOldLab.contains ff && !bad.getD u true && !(labels[u]!).contains kk then
                        if checkLabelClash (labels[u]!) kk then bad := bad.set! u true
                        else
                          labels := labels.modify u (·.insert kk)
                          labelList := labelList.modify u (·.push kk)
                          queue := queue.push (u, kk)
              reused := true
              added := true
              changed := true
              step6Dirty := true
              step6aEdgeDirty := true
        if !reused && !seedKnownBad && rep.size < maxNodes then
          let uNew := rep.size
          rep := rep.push f
          let labN : Std.HashSet Nat := {}
          let llN : Array Nat := #[]
          let mut loN : Std.HashSet Nat := {}
          for rRef in sctx.ctx.refIds do
            for supR in sctx.ix.superRoles.getD rRef #[] do
              loN := loN.insert supR
              loN := loN.insert (sctx.ix.inverse.getD supR supR)
          labels := labels.push labN
          labelList := labelList.push llN
          out := out.push #[]
          inn := inn.push #[(ρ, u)]
          loops := loops.push loN
          bad := bad.push false
          repairedBad := repairedBad.push false
          affAlls := affAlls.push #[]
          unsupClean := unsupClean.push false
          nextGroup := nextGroup.push 0
          seedToNode := seedToNode.insert seedKey uNew
          let grp := nextGroup[u]!
          nextGroup := nextGroup.set! u (grp + 1)
          out := out.modify u (·.push { role := ρ, filler := f, target := .localNode uNew, count := cnt, group := grp })
          for k in seedArr do
            if !bad.getD uNew true && !(labels[uNew]!).contains k then
              if checkLabelClash (labels[uNew]!) k then bad := bad.set! uNew true
              else
                labels := labels.modify uNew (·.insert k)
                labelList := labelList.modify uNew (·.push k)
                queue := queue.push (uNew, k)
          added := true
          changed := true
          step6Dirty := true
          step6aEdgeDirty := true

      if !added then
        bad := bad.set! u true

    -- New witnesses are not named. Pushing this inside the loop would copy the whole array for each
    -- of them: the loop body's continuation keeps a reference to `hasNom`.
    while hasNom.size < rep.size do hasNom := hasNom.push false

    -- 4. Resolve `.max` qualifier deciding & `maxTightParent` on `maxNodesArr`
    for u in maxNodesArr do
      if u ≥ rep.size || bad.getD u true then continue
      for j in (labelList[u]!).filter (fun j => match t.nodes.getD j .top with | .max .. => true | _ => false) do
        if bad.getD u true then break
        if let .max cnt sRole d := t.nodes.getD j .top then
          if sctx.ctx.affSet.contains sRole then
            bad := bad.set! u true; break
          if (loops[u]!).contains sRole then
            let dec := (labels[u]!).contains d || match sctx.dualOf.getD d none with
              | some nd => (labels[u]!).contains nd | none => false
            if !dec then
              match sctx.dualOf.getD d none with
              | some nd =>
                if !checkLabelClash (labels[u]!) nd then
                  labels := labels.modify u (·.insert nd)
                  labelList := labelList.modify u (·.push nd)
                  queue := queue.push (u, nd); changed := true
                else if !checkLabelClash (labels[u]!) d then
                  labels := labels.modify u (·.insert d)
                  labelList := labelList.modify u (·.push d)
                  queue := queue.push (u, d); changed := true
                else bad := bad.set! u true
              | none => bad := bad.set! u true
          for e in out[u]! do
            if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
              match e.target with
              | .localNode u' =>
                if u' < rep.size && !bad.getD u' true then
                  let dec := (labels[u']!).contains d || match sctx.dualOf.getD d none with
                    | some nd => (labels[u']!).contains nd | none => false
                  if !dec then
                    match sctx.dualOf.getD d none with
                    | some nd =>
                      if !checkLabelClash (labels[u']!) nd then
                        labels := labels.modify u' (·.insert nd)
                        labelList := labelList.modify u' (·.push nd)
                        queue := queue.push (u', nd); changed := true
                      else if !checkLabelClash (labels[u']!) d then
                        labels := labels.modify u' (·.insert d)
                        labelList := labelList.modify u' (·.push d)
                        queue := queue.push (u', d); changed := true
                      else bad := bad.set! u true
                    | none => bad := bad.set! u true
              | .satNode v =>
                let vLab := sctx.st.labels.getD v {}
                let dec := vLab.contains d || match sctx.dualOf.getD d none with
                  | some nd => vLab.contains nd | none => false
                if !dec then bad := bad.set! u true
          if !bad.getD u true then
            let mut grps : Std.HashMap Nat Nat := {}
            for e in out[u]! do
              if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
                let tLab := match e.target with
                  | .localNode u' => labels.getD u' {}
                  | .satNode v => sctx.st.labels.getD v {}
                if tLab.contains d then
                  grps := grps.alter e.group fun o => some (max e.count (o.getD 0))
            let selfC := if (loops[u]!).contains sRole && (labels[u]!).contains d then 1 else 0
            let mc := grps.toArray.foldl (fun acc x => acc + x.2) selfC
            if mc > cnt && _round + 2 < maxRounds then
              -- First split any qualifying edge with `count ≥ 2` into unit-count groups so distinct
              -- fillers (e.g. disjoint subclasses of `d`) can absorb the units via group merging!
              let edgesCur := out[u]!
              let mut splitDone := false
              let mut edgesSplit : Array LocalEdge := Array.mkEmpty edgesCur.size
              for e in edgesCur do
                if e.count ≥ 2 && (sctx.ix.superRoles.getD e.role #[]).contains sRole then
                  let tLab := match e.target with
                    | .localNode u' => labels.getD u' {}
                    | .satNode v => sctx.st.labels.getD v {}
                  if tLab.contains d then
                    edgesSplit := edgesSplit.push { e with count := 1 }
                    for _k in [1:e.count] do
                      let grpNew := nextGroup[u]!
                      nextGroup := nextGroup.set! u (grpNew + 1)
                      edgesSplit := edgesSplit.push { e with count := 1, group := grpNew }
                      if let .localNode u' := e.target then
                        inn := inn.modify u' (·.push (e.role, u))
                    splitDone := true
                  else edgesSplit := edgesSplit.push e
                else edgesSplit := edgesSplit.push e
              if splitDone then
                out := out.set! u edgesSplit
                changed := true
                step6Dirty := true
                step6aEdgeDirty := true
              let mut curMc := mc
              for _mIter in [0:mc] do
               if curMc ≤ cnt then break
               let mut qualGroups : Array (Nat × LocalTarget) := #[]
               let mut seenG : Std.HashSet Nat := {}
               for e in out[u]! do
                 if (sctx.ix.superRoles.getD e.role #[]).contains sRole then
                   let tLab := match e.target with
                     | .localNode u' => labels.getD u' {}
                     | .satNode v => sctx.st.labels.getD v {}
                   if tLab.contains d && !seenG.contains e.group then
                     seenG := seenG.insert e.group
                     qualGroups := qualGroups.push (e.group, e.target)
               if qualGroups.size ≤ 1 then break
               let canMergeGroups := fun (edgesU : Array LocalEdge) (g1 g2 : Nat) => Id.run do
                 for e1 in edgesU do
                   if e1.group != g1 then continue
                   let s1 := sctx.ix.superRoles.getD e1.role #[]
                   for e2 in edgesU do
                     if e2.group != g2 then continue
                     let s2 := sctx.ix.superRoles.getD e2.role #[]
                     for ρ in sctx.ctx.asymIds do
                       if s1.contains ρ && s2.contains (sctx.ix.inverse.getD ρ ρ) then return false
                     for (a, b) in sctx.ctx.disjIds do
                       if s1.contains a && s2.contains b then return false
                       if s1.contains (sctx.ix.inverse.getD a a) && s2.contains (sctx.ix.inverse.getD b b) then return false
                 return true
               let mut merged := false
               for aIdx in [0:qualGroups.size] do
                 if merged then break
                 let (g1, t1) := qualGroups.getD aIdx (0, .localNode 0)
                 for bIdx in [aIdx+1:qualGroups.size] do
                   let (g2, t2) := qualGroups.getD bIdx (0, .localNode 0)
                   if t1 == t2 &&
                      mergesBreakMinLevel c sctx labels hasNom labelList[u]! (out[u]!) sRole d g1 g2 true == 0 &&
                      canMergeGroups (out[u]!) g1 g2 then
                     let newEs := (out[u]!).map fun (e : LocalEdge) => if e.group == g2 then { e with group := g1 } else e
                     out := out.set! u newEs
                     changed := true; step6Dirty := true; step6aEdgeDirty := true; merged := true; curMc := curMc - 1; break
               -- Second try merging a group `gFrom` into an existing target `tKeep` whose labels
               -- already contain all fillers of `gFrom` (zero new nodes!)
               if !merged && qualGroups.size ≥ 2 then
                 for aIdx in [0:qualGroups.size] do
                   if merged then break
                   let (g1, t1) := qualGroups.getD aIdx (0, .localNode 0)
                   for bIdx in [aIdx+1:qualGroups.size] do
                     let (g2, t2) := qualGroups.getD bIdx (0, .localNode 0)
                     if t1 == t2 ||
                        mergesBreakMinLevel c sctx labels hasNom labelList[u]! (out[u]!) sRole d g1 g2 false > 0 ||
                        !canMergeGroups (out[u]!) g1 g2 then continue
                     let lab1 := match t1 with
                       | .localNode u1 => labels.getD u1 {}
                       | .satNode v1 => sctx.st.labels.getD v1 {}
                     let lab2 := match t2 with
                       | .localNode u2 => labels.getD u2 {}
                       | .satNode v2 => sctx.st.labels.getD v2 {}
                     let sub12 := (out[u]!).all fun e => e.group != g1 || lab2.contains e.filler
                     let sub21 := !sub12 && (out[u]!).all fun e => e.group != g2 || lab1.contains e.filler
                     let keepTarget? : Option LocalTarget :=
                       if sub12 then some t2 else if sub21 then some t1 else none
                     if let some tKeep := keepTarget? then
                       -- Verify `tKeep` accepts all edges of the absorbed group
                       let gAbs := if sub12 then g1 else g2
                       let okAbs : Bool := match tKeep with
                         | .satNode vK =>
                           (out[u]!).all fun e =>
                             if e.group != gAbs then true
                             else
                               let (okG, bn) := canGraftSat (labels[u]!) (labelList[u]!) e.role e.filler e.count vK
                               okG && bn.isEmpty
                         | .localNode uK =>
                           !hasMaxNode.contains uK &&
                           (out[u]!).all fun e =>
                             if e.group != gAbs then true
                             else !hasNom.getD uK false || e.count ≤ 1
                       if okAbs then
                         let gMin := min g1 g2
                         let newEs := (out[u]!).map fun (e : LocalEdge) =>
                           if e.group == g1 || e.group == g2 then { e with group := gMin, target := tKeep } else e
                         out := out.set! u newEs
                         step6Dirty := true
                         step6aEdgeDirty := true
                         if let .localNode u1 := t1 then
                           inn := inn.modify u1 (·.filter fun p => p.2 != u)
                           for e in newEs do
                             if e.target == .localNode u1 then inn := inn.modify u1 (·.push (e.role, u))
                         if let .localNode u2 := t2 then
                           inn := inn.modify u2 (·.filter fun p => p.2 != u)
                           for e in newEs do
                             if e.target == .localNode u2 then inn := inn.modify u2 (·.push (e.role, u))
                         changed := true; merged := true; curMc := curMc - 1; break
               if !merged && qualGroups.size ≥ 2 then
                 for aIdx in [0:qualGroups.size] do
                   if merged then break
                   let (g1, t1) := qualGroups.getD aIdx (0, .localNode 0)
                   for bIdx in [aIdx+1:qualGroups.size] do
                     let (g2, t2) := qualGroups.getD bIdx (0, .localNode 0)
                     if t1 == t2 ||
                        mergesBreakMinLevel c sctx labels hasNom labelList[u]! (out[u]!) sRole d g1 g2 false > 0 ||
                        !canMergeGroups (out[u]!) g1 g2 then continue
                     let ll1 : Array Nat := match t1 with
                       | .localNode u1 => labelList.getD u1 #[]
                       | .satNode v1 => sctx.st.labelList.getD v1 #[]
                     let ll2 : Array Nat := match t2 with
                       | .localNode u2 => labelList.getD u2 #[]
                       | .satNode v2 => sctx.st.labelList.getD v2 #[]
                     let mut mSet : Std.HashSet Nat := {}
                     let mut clashM := false
                     for k in ll1 do
                       if !mSet.contains k then
                         if checkLabelClash mSet k then clashM := true; break
                         mSet := mSet.insert k
                     if !clashM then
                       for k in ll2 do
                         if !mSet.contains k then
                           if checkLabelClash mSet k then clashM := true; break
                           mSet := mSet.insert k
                     if clashM then continue
                     let seedArr := mSet.toArray.qsort (· < ·)
                     let uTarget? : Option Nat ← match seedToNode[(0, seedArr)]? with
                       | some uOld =>
                         if uOld < rep.size && !bad.getD uOld true then pure (some uOld) else pure none
                       | none =>
                         if rep.size < maxNodes then
                           let uNew := rep.size
                           let repK := match t1 with
                             | .localNode u1 => rep.getD u1 d
                             | .satNode v1 => sctx.st.rep.getD v1 d
                           rep := rep.push repK
                           let mut loN : Std.HashSet Nat := {}
                           for rRef in sctx.ctx.refIds do
                             for supR in sctx.ix.superRoles.getD rRef #[] do
                               loN := loN.insert supR
                               loN := loN.insert (sctx.ix.inverse.getD supR supR)
                           labels := labels.push {}
                           labelList := labelList.push #[]
                           out := out.push #[]
                           inn := inn.push #[]
                           loops := loops.push loN
                           bad := bad.push false
                           repairedBad := repairedBad.push false
                           hasNom := hasNom.push false
                           affAlls := affAlls.push #[]
                           unsupClean := unsupClean.push false
                           nextGroup := nextGroup.push 0
                           seedToNode := seedToNode.insert (0, seedArr) uNew
                           for k in seedArr do
                             if !bad.getD uNew true && !(labels[uNew]!).contains k then
                               if checkLabelClash (labels[uNew]!) k then bad := bad.set! uNew true
                               else
                                 labels := labels.modify uNew (·.insert k)
                                 labelList := labelList.modify uNew (·.push k)
                                 queue := queue.push (uNew, k)
                           pure (some uNew)
                         else pure none
                     if let some uM := uTarget? then
                       let gMin := min g1 g2
                       let mut newEs : Array LocalEdge := Array.mkEmpty (out[u]!).size
                       for e in out[u]! do
                         if e.group == g1 || e.group == g2 then
                           newEs := newEs.push { e with group := gMin, target := .localNode uM }
                         else
                           newEs := newEs.push e
                       out := out.set! u newEs
                       step6Dirty := true
                       step6aEdgeDirty := true
                       if let .localNode u1 := t1 then
                         inn := inn.modify u1 (·.filter fun p => p.2 != u)
                         for e in newEs do
                           if e.target == .localNode u1 then inn := inn.modify u1 (·.push (e.role, u))
                       if let .localNode u2 := t2 then
                         inn := inn.modify u2 (·.filter fun p => p.2 != u)
                         for e in newEs do
                           if e.target == .localNode u2 then inn := inn.modify u2 (·.push (e.role, u))
                       for e in newEs do
                         if e.group == gMin then inn := inn.modify uM (·.push (e.role, u))
                       changed := true; merged := true; curMc := curMc - 1; break
               if !merged then break
              if curMc > cnt && _round + 3 < maxRounds then
                bad := bad.set! u true
            else if mc == cnt && !hasNom.getD u false then
              let invS := sctx.ix.inverse.getD sRole sRole
              for (rIn, pSrc) in inn[u]! do
                if pSrc < rep.size && !bad.getD pSrc true && (sctx.ix.superRoles.getD rIn #[]).contains invS then
                  if (labels[pSrc]!).contains d then
                    bad := bad.set! pSrc true
                  else
                    match sctx.dualOf.getD d none with
                    | some nd =>
                      if !(labels[pSrc]!).contains nd then
                        if !checkLabelClash (labels[pSrc]!) nd then
                          labels := labels.modify pSrc (·.insert nd)
                          labelList := labelList.modify pSrc (·.push nd)
                          queue := queue.push (pSrc, nd); changed := true
                        else
                          bad := bad.set! pSrc true
                    | none => bad := bad.set! pSrc true

    -- 5. Resolve `unsupTBox` (only if non-empty, skipping unchanged nodes, keyed by positive conjunct)
    if !sctx.ctx.unsupTBox.isEmpty then
      for u in [0:rep.size] do
        if bad.getD u true || unsupClean.getD u false then continue
        let mut uModified := false
        let viol : Array (Nat × Nat) := Id.run do
          let labU0 := labels[u]!
          let mut acc : Array (Nat × Nat) := #[]
          for (lhs, rhs) in unsupKeyless do
            if !labU0.contains rhs && !checkUnsupRefutedShared c sctx labU0 (t.nodes.size + 1) lhs then
              acc := acc.push (lhs, rhs)
          if !unsupByKey.isEmpty then
            for k in labelList[u]! do
              for (lhs, rhs) in unsupByKey.getD k #[] do
                if !labU0.contains rhs && !checkUnsupRefutedShared c sctx labU0 (t.nodes.size + 1) lhs then
                  acc := acc.push (lhs, rhs)
          return acc
        for (lhs, rhs) in viol do
          if bad.getD u true then break
          if !(labels[u]!).contains rhs && !checkUnsupRefutedShared c sctx (labels[u]!) (t.nodes.size + 1) lhs then
            let duals := collectUnsupDualsShared c sctx (t.nodes.size + 1) lhs
            let mut fixed := false
            for nk in duals do
              match t.nodes.getD nk .top with
              | .some ρ f | .min 1 ρ f =>
                let alreadyWit := ((loops[u]!).contains ρ && (labels[u]!).contains f) ||
                  (out[u]!).any fun e =>
                    (sctx.ix.superRoles.getD e.role #[]).contains ρ &&
                    (match e.target with
                     | .localNode u' => (labels.getD u' {}).contains f
                     | .satNode v => (sctx.st.labels.getD v {}).contains f)
                if alreadyWit && !checkLabelClash (labels[u]!) nk then
                  labels := labels.modify u (·.insert nk)
                  labelList := labelList.modify u (·.push nk)
                  queue := queue.push (u, nk); changed := true; uModified := true; fixed := true; break
              | .min .. => pure ()
              | .max cntM sM dM =>
                -- Don't introduce a `.max cntM sM dM` if `u` already has `mc > cntM` or an edge with `count > cntM`
                let hasOverEdge := (out[u]!).any fun e =>
                  e.count > cntM && (sctx.ix.superRoles.getD e.role #[]).contains sM &&
                  (match e.target with
                   | .localNode u' => (labels.getD u' {}).contains dM
                   | .satNode v => (sctx.st.labels.getD v {}).contains dM)
                let hasOverMin := (labelList[u]!).any fun k0 =>
                  match t.nodes.getD k0 .top with
                  | .min kMin rMin fMin =>
                    kMin > cntM && (sctx.ix.superRoles.getD rMin #[]).contains sM && fMin == dM
                  | _ => false
                if !hasOverEdge && !hasOverMin && !checkLabelClash (labels[u]!) nk then
                  labels := labels.modify u (·.insert nk)
                  labelList := labelList.modify u (·.push nk)
                  queue := queue.push (u, nk); changed := true; uModified := true; fixed := true; break
              | _ =>
                if !checkLabelClash (labels[u]!) nk then
                  labels := labels.modify u (·.insert nk)
                  labelList := labelList.modify u (·.push nk)
                  queue := queue.push (u, nk); changed := true; uModified := true; fixed := true; break
            let rhsNom := rhsImpliesNom.contains rhs
            if !fixed && (rhsNom || (allowCritNoms && hasNom.getD u false)) then
              for nk in duals do
                let rOpt : Option Nat := match t.nodes.getD nk .top with
                  | .some ρ _ | .min 1 ρ _ => some ρ
                  | _ => none
                if let some ρ := rOpt then
                  let supR := sctx.ix.superRoles.getD ρ #[]
                  let hasRelMax := (labelList[u]!).any fun k0 =>
                    match t.nodes.getD k0 .top with
                    | .max _ sM _ => supR.contains sM
                    | _ => false
                  let okExist := !hasRelMax && (rhsNom ||
                    (labelList[u]!).any fun k0 =>
                      match t.nodes.getD k0 .top with
                      | .all ρ' _ => supR.contains ρ'
                      | _ => false)
                  if okExist && !checkLabelClash (labels[u]!) nk then
                    labels := labels.modify u (·.insert nk)
                    labelList := labelList.modify u (·.push nk)
                    queue := queue.push (u, nk); changed := true; uModified := true; fixed := true; break
            if !fixed && !checkLabelClash (labels[u]!) rhs then
              labels := labels.modify u (·.insert rhs)
              labelList := labelList.modify u (·.push rhs)
              queue := queue.push (u, rhs); changed := true; uModified := true; fixed := true
            if !fixed then
              -- `rhs` clashed with `labels[u]`: refute `lhs` by introducing an existential dual
              -- (`.some` / `.min 1`) when it has no conflicting `.max` on `u`.
              for nk in duals do
                let rOpt : Option Nat := match t.nodes.getD nk .top with
                  | .some ρ _ | .min 1 ρ _ => some ρ
                  | _ => none
                if let some ρ := rOpt then
                  let supR := sctx.ix.superRoles.getD ρ #[]
                  let hasRelMax := (labelList[u]!).any fun k0 =>
                    match t.nodes.getD k0 .top with
                    | .max _ sM _ => supR.contains sM
                    | _ => false
                  if !hasRelMax && !checkLabelClash (labels[u]!) nk then
                    labels := labels.modify u (·.insert nk)
                    labelList := labelList.modify u (·.push nk)
                    queue := queue.push (u, nk); changed := true; uModified := true; fixed := true; break
            if !fixed then bad := bad.set! u true
        if !uModified && !bad.getD u true then
          unsupClean := unsupClean.set! u true

    -- 6. Chain-universal and chain-existential propagation (only when `auto?.isSome`)
    -- It rescans the whole graph, so it waits while new labels are still being propagated: a chain
    -- of witnesses adds one node per round. The second half of the rounds is left for its results.
    let settling := qHead < queue.size && 2 * _round < maxRounds
    if (changed || step6Dirty) && !settling then
     let runStep6All := step6Dirty
     let runStep6aEdge := step6aEdgeDirty
     let onlyPairs? : Option (Std.HashSet Nat) :=
       if runStep6aEdge then none
       else if step6aNewAlls.isEmpty then some {}
       else some step6aNewAlls
     step6Dirty := false
     step6aEdgeDirty := false
     step6aNewAlls := {}
     if let some auto := sctx.ctx.auto? then
      let curM := rep.size
      let mut missSatList : Array Nat := #[]
      let mut missSatV : Std.HashSet Nat := {}
      if runStep6All && (runStep6aEdge || (match onlyPairs? with | some s => !s.isEmpty | none => true)) then
        let (nullAdds, missSatList0, badNodes) :=
          Observability.timed "coupled.shared.step6"
            (fun _ => sharedStep6Run sctx auto curM maxNodes rep.size critNodes labels out inn loops bad affAlls onlyPairs?)
            (fun r => [("m", .nat curM), ("q", .nat auto.numStates), ("edge", .bool runStep6aEdge),
                       ("only", .nat (match onlyPairs? with | some s => s.size | none => 0)),
                       ("adds", .nat r.1.size), ("miss", .nat r.2.1.size), ("bad", .nat r.2.2.size)])
        missSatList := missSatList0
        missSatV := missSatList0.foldl (fun s v => s.insert v) {}
        for uB in badNodes do bad := bad.set! uB true
        for (u, g') in nullAdds do
          if !bad.getD u true && !(labels[u]!).contains g' then
            if checkLabelClash (labels[u]!) g' then bad := bad.set! u true
            else
              labels := labels.modify u (·.insert g')
              labelList := labelList.modify u (·.push g')
              queue := queue.push (u, g'); changed := true
      -- 6b. Chain-existential backward propagation (when `!chainExistTriples.isEmpty` and edges/loops changed)
      if runStep6All && !sctx.ctx.chainExistTriples.isEmpty then
        let fStride := max 1 t.nodes.size
        let mut locWit : Array (Std.HashSet Nat) := Array.replicate curM {}
        let mut witQU : Array Nat := #[]
        let mut witQQ : Array Nat := #[]
        let mut witQF : Array Nat := #[]
        let mut deadAdds : Array (Nat × Nat) := #[]
        for u in [0:curM] do
          if bad.getD u true then continue
          for f in labelList[u]! do
            for q in sctx.ctx.accStatesForFiller.getD f #[] do
              if (sctx.ctx.revStepMap.getD q {}).isEmpty then
                for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                  if !(labels[u]!).contains k then deadAdds := deadAdds.push (u, k)
              else
                let pk := q * fStride + f
                if !(locWit[u]!).contains pk then
                  locWit := locWit.modify u (·.insert pk)
                  witQU := witQU.push u; witQQ := witQQ.push q; witQF := witQF.push f
          for e in out[u]! do
            if let .satNode v := e.target then
              let cv := sctx.ctx.stCanonArr.getD v v
              for (q, q') in sctx.relStepsByRole.getD e.role #[] do
                let isDead := (sctx.ctx.revStepMap.getD q {}).isEmpty
                for f in sctx.ctx.witnessedAt.getD (cv, q') {} do
                  if isDead then
                    for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                      if !(labels[u]!).contains k then deadAdds := deadAdds.push (u, k)
                  else
                    let pk := q * fStride + f
                    if !(locWit[u]!).contains pk then
                      locWit := locWit.modify u (·.insert pk)
                      witQU := witQU.push u; witQQ := witQQ.push q; witQF := witQF.push f
        let mut wh := 0
        while wh < witQU.size do
          let u' := witQU[wh]!
          let q' := witQQ[wh]!
          let f := witQF[wh]!
          wh := wh + 1
          let rmap := sctx.ctx.revStepMap.getD q' {}
          if rmap.isEmpty then continue
          for (a, u) in inn[u']! do
            if u < curM && !bad.getD u true then
              for q in rmap.getD a #[] do
                if (sctx.ctx.revStepMap.getD q {}).isEmpty then
                  for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                    if !(labels[u]!).contains k then deadAdds := deadAdds.push (u, k)
                else
                  let pk := q * fStride + f
                  if !(locWit[u]!).contains pk then
                    locWit := locWit.modify u (·.insert pk)
                    witQU := witQU.push u; witQQ := witQQ.push q; witQF := witQF.push f
          for e in out[u']! do
            if let .localNode u := e.target then
              if u < curM && !bad.getD u true then
                let a := sctx.ix.inverse.getD e.role e.role
                for q in rmap.getD a #[] do
                  if (sctx.ctx.revStepMap.getD q {}).isEmpty then
                    for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                      if !(labels[u]!).contains k then deadAdds := deadAdds.push (u, k)
                  else
                    let pk := q * fStride + f
                    if !(locWit[u]!).contains pk then
                      locWit := locWit.modify u (·.insert pk)
                      witQU := witQU.push u; witQQ := witQQ.push q; witQF := witQF.push f
          for a in loops[u']! do
            for q in rmap.getD a #[] do
              if (sctx.ctx.revStepMap.getD q {}).isEmpty then
                for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                  if !(labels[u']!).contains k then deadAdds := deadAdds.push (u', k)
              else
                let pk := q * fStride + f
                if !(locWit[u']!).contains pk then
                  locWit := locWit.modify u' (·.insert pk)
                  witQU := witQU.push u'; witQQ := witQQ.push q; witQF := witQF.push f
        for (u, k) in deadAdds do
          if !bad.getD u true && !(labels[u]!).contains k then
            if checkLabelClash (labels[u]!) k then
              bad := bad.set! u true
            else
              labels := labels.modify u (·.insert k)
              labelList := labelList.modify u (·.push k)
              queue := queue.push (u, k)
              changed := true
              step6Dirty := true
        for wi in [0:witQU.size] do
          let u := witQU[wi]!
          if u < curM && !bad.getD u true then
            let q := witQQ[wi]!
            let f := witQF[wi]!
            for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
              if !(labels[u]!).contains k then
                if checkLabelClash (labels[u]!) k then
                  bad := bad.set! u true
                else
                  labels := labels.modify u (·.insert k)
                  labelList := labelList.modify u (·.push k)
                  queue := queue.push (u, k)
                  changed := true
                  step6Dirty := true
        -- Materialize non-nominal `.satNode v`s that gain a missing chain-existential via `inv(e.role)`.
        for u in [0:curM] do
          if bad.getD u true || (locWit[u]!).isEmpty then continue
          let locWitU := locWit[u]!
          for e in out[u]! do
            if let .satNode v := e.target then
              if !sctx.ctx.stHasNom.getD v false && !missSatV.contains v &&
                 rep.size + missSatList.size < maxNodes then
                let invA := sctx.ix.inverse.getD e.role e.role
                let relSteps := sctx.relStepsByRole.getD invA #[]
                if !relSteps.isEmpty then
                  let cv := sctx.ctx.stCanonArr.getD v v
                  let vLab := sctx.st.labels.getD v {}
                  let mut needMat := false
                  for pk in locWitU do
                    let q' := pk / fStride
                    let f := pk % fStride
                    for (q, qTo) in relSteps do
                      if qTo == q' && !(sctx.ctx.witnessedAt.getD (cv, q) {}).contains f then
                        for k in sctx.ctx.initToChainAntesF.getD (q, f) #[] do
                          if !vLab.contains k then needMat := true; break
                        if needMat then break
                    if needMat then break
                  if needMat then
                    missSatV := missSatV.insert v
                    missSatList := missSatList.push v
      -- Cleanly materialize the small set of non-nominal `.satNode v`s that blocked chain-universal
      -- or chain-existential propagation, and redirect all local edges pointing to them in a single pass.
      if !missSatList.isEmpty then
        let mut newMatMap : Std.HashMap Nat Nat := {}
        for v in missSatList do
          match satToLoc[v]? with
          | some uExisting => newMatMap := newMatMap.insert v uExisting
          | none =>
            if rep.size < maxNodes then
              let uV := rep.size
              let vEdgesSt := sctx.st.out.getD v #[]
              let mut vLocEdges : Array LocalEdge := Array.mkEmpty vEdgesSt.size
              let mut vMaxGrp := 0
              for e' in vEdgesSt do
                if e'.group + 1 > vMaxGrp then vMaxGrp := e'.group + 1
                match satToLoc[e'.target]? with
                | some u' =>
                  vLocEdges := vLocEdges.push {
                    role := e'.role, filler := e'.filler, target := .localNode u',
                    count := e'.count, group := e'.group
                  }
                | none =>
                  vLocEdges := vLocEdges.push {
                    role := e'.role, filler := e'.filler, target := .satNode e'.target,
                    count := e'.count, group := e'.group
                  }
              rep := rep.push (sctx.st.rep.getD v 0)
              labels := labels.push (sctx.st.labels.getD v {})
              labelList := labelList.push (sctx.st.labelList.getD v #[])
              loops := loops.push (sctx.st.loops.getD v {})
              out := out.push vLocEdges
              inn := inn.push #[]
              bad := bad.push false
              repairedBad := repairedBad.push false
              hasNom := hasNom.push false
              let vLLMat := sctx.st.labelList.getD v #[]
              let mut vAff : Array (Nat × Nat) := #[]
              for j in vLLMat do
                if sctx.isAffAllArr.getD j false then
                  if let .all ρ' g' := t.nodes.getD j .top then vAff := vAff.push (ρ', g')
              affAlls := affAlls.push vAff
              unsupClean := unsupClean.push false
              nextGroup := nextGroup.push vMaxGrp
              satToLoc := satToLoc.insert v uV
              newMatMap := newMatMap.insert v uV
              for e' in vLocEdges do
                if let .localNode u' := e'.target then
                  if u' < inn.size then
                    inn := inn.modify u' (·.push (e'.role, uV))
              for j in sctx.st.labelList.getD v #[] do
                if sctx.isDataId.getD j false && !hasDataNode.contains uV then
                  hasDataNode := hasDataNode.insert uV; dataNodes := dataNodes.push uV
                if let .max .. := t.nodes.getD j .top then
                  if !hasMaxNode.contains uV then
                    hasMaxNode := hasMaxNode.insert uV; maxNodesArr := maxNodesArr.push uV
        -- Single pass: redirect all `.satNode v` edges in `out[0..rep.size)` where `v ∈ newMatMap`
        for u in [0:rep.size] do
          if bad.getD u true then continue
          let es := out[u]!
          let hasHit := es.any fun e => match e.target with
            | .satNode v => newMatMap.contains v
            | .localNode _ => false
          if hasHit then
            let newEs := es.map fun e => match e.target with
              | .satNode v => match newMatMap[v]? with
                | some uV => { e with target := .localNode uV }
                | none => e
              | .localNode _ => e
            for e in es do
              if let .satNode v := e.target then
                if let some uV := newMatMap[v]? then
                  inn := inn.modify uV (·.push (e.role, u))
            out := out.set! u newEs
            changed := true
            step6Dirty := true
            step6aEdgeDirty := true

    if !changed && qHead ≥ queue.size && eHead ≥ newExists.size && openDisjNodes.isEmpty then
      break

  -- 7. Data CSP validation on `dataNodes`
  for u in dataNodes do
    if u ≥ rep.size || bad.getD u true then continue
    let mut ds : List Concept := []
    for j in labelList[u]! do
      if sctx.isDataId.getD j false then ds := c.concept j :: ds
    if !ds.isEmpty then
      let csp := mkSubjectsDataCSP p [(0, ds)] []
      if !csp.isSROIQD || (solveDataCSP csp).isNone then
        bad := bad.set! u true

  -- 8. Pre-compaction per-node hygiene check & backward `bad` pruning
  let curM := rep.size
  let (bad8, usedNomOverride) :=
    sharedStep8Hygiene t sctx curM labels labelList out inn loops hasNom satToLoc allowCritNoms bad
  bad := bad8

  -- Ensure all surviving nominal-bearing nodes agree with `usedNomOverride` (handles nodes without
  -- extra labels that share a nominal with an overriding node).
  if !usedNomOverride.isEmpty then
    for u in [0:curM] do
      if bad.getD u true || !hasNom.getD u false then continue
      let lab := labels[u]!
      let ll := labelList[u]!
      for j in ll do
        if let .atom (.nom _ true) := t.nodes.getD j .top then
          if let some r := sctx.st.nodeOf[j]? then
            if let some uPrev := usedNomOverride[r]? then
              if bad.getD uPrev true ||
                 (uPrev != u && !(ll.all (labels[uPrev]!).contains && (labelList[uPrev]!).all lab.contains)) then
                bad := bad.set! u true; break

  -- Redirect edges pointing to an overridden `.satNode r` to `.localNode uOv` when safe;
  -- mark any node still pointing to a deactivated `.satNode v` as `bad`.
  let mut deactSet : Std.HashSet Nat := {}
  for (r, _) in usedNomOverride do
    deactSet := deactSet.insert r
    for v in sctx.ctx.stNomUsers.getD r #[] do
      deactSet := deactSet.insert v
  if !deactSet.isEmpty then
    for u in [0:curM] do
      if bad.getD u true then continue
      let mut newEdges : Array LocalEdge := Array.mkEmpty (out[u]!).size
      let mut okU := true
      for e in out[u]! do
        match e.target with
        | .satNode v =>
          if deactSet.contains v then
            match usedNomOverride[v]? with
            | some uOv =>
              if uOv < curM && !bad.getD uOv true then
                let invSups := sctx.ix.superRoles.getD (sctx.ix.inverse.getD e.role e.role) #[]
                let sup := sctx.ix.superRoles.getD e.role #[]
                let labU := labels[u]!
                let labOv := labels[uOv]!
                let backAllOk := (labelList[uOv]!).all fun j =>
                  match t.nodes.getD j .top with
                  | .all ρ' g' => !invSups.contains ρ' || labU.contains g'
                  | .max _ sRole _ => !invSups.contains sRole
                  | _ => true
                let fwdAllOk := (labelList[u]!).all fun j =>
                  match t.nodes.getD j .top with
                  | .all ρ' g' => !sup.contains ρ' || labOv.contains g'
                  | _ => true
                let existOk := sup.all fun r =>
                  sctx.ctx.affSet.contains r ||
                  (sctx.ctx.existByRole.getD r #[]).all fun (ff, kk) => !labOv.contains ff || labU.contains kk
                let invExistOk := invSups.all fun r =>
                  sctx.ctx.affSet.contains r ||
                  (sctx.ctx.existByRole.getD r #[]).all fun (ff, kk) => !labU.contains ff || labOv.contains kk
                if backAllOk && fwdAllOk && existOk && invExistOk && !hasMaxNode.contains uOv then
                  newEdges := newEdges.push { e with target := .localNode uOv }
                  inn := inn.modify uOv (·.push (e.role, u))
                else
                  okU := false; break
              else
                okU := false; break
            | none =>
              okU := false; break
          else
            newEdges := newEdges.push e
        | .localNode _ =>
          newEdges := newEdges.push e
      if !okU then
        bad := bad.set! u true
      else
        out := out.set! u newEdges

  -- Propagate `bad` backward along live `out` edges until fixpoint (never trust stale `inn`!)
  let mut liveInn : Array (Array Nat) := Array.replicate curM #[]
  for u in [0:curM] do
    if !bad.getD u true then
      for e in out[u]! do
        if let .localNode u' := e.target then
          if u' < curM then
            liveInn := liveInn.modify u' (·.push u)
  let mut badQ : Array Nat := #[]
  for u in [0:curM] do
    if bad.getD u false then badQ := badQ.push u
  let mut bh := 0
  while bh < badQ.size do
    let uBad := badQ[bh]!
    bh := bh + 1
    for pSrc in liveInn[uBad]! do
      if pSrc < curM && !bad.getD pSrc true then
        bad := bad.set! pSrc true
        badQ := badQ.push pSrc

  -- 9. Compact surviving nodes `0 .. m' - 1`
  let mut oldToNew : Array Nat := Array.replicate curM 0
  let mut survived : Array Nat := #[]
  for u in [0:curM] do
    if !bad.getD u true then
      oldToNew := oldToNew.set! u survived.size
      survived := survived.push u
  let m' := survived.size
  if m' == 0 then return none

  let mut cRep : Array Nat := Array.mkEmpty m'
  let mut cLabels : Array (Std.HashSet Nat) := Array.mkEmpty m'
  let mut cLabelList : Array (Array Nat) := Array.mkEmpty m'
  let mut cOut : Array (Array LocalEdge) := Array.mkEmpty m'
  let mut cLoops : Array (Std.HashSet Nat) := Array.mkEmpty m'
  for i in [0:m'] do
    let u := survived[i]!
    cRep := cRep.push rep[u]!
    cLabels := cLabels.push labels[u]!
    cLabelList := cLabelList.push labelList[u]!
    cLoops := cLoops.push loops[u]!
    let remapped := (out[u]!).map fun e =>
      match e.target with
      | .localNode u' => { e with target := .localNode oldToNew[u']! }
      | .satNode _v => e
    cOut := cOut.push remapped

  -- Attach `nomOverrides` for surviving nodes that extend overridable nominal saturation nodes
  let mut nomOverrides : Array (Nat × Nat) := #[]
  let mut overriddenR : Std.HashSet Nat := {}
  let mut claimedNew : Std.HashSet Nat := {}
  for i in [0:m'] do
    let uOld := survived[i]!
    if !hasNom.getD uOld false then continue
    let ll := cLabelList[i]!
    for j in ll do
      if let .atom (.nom _ true) := t.nodes.getD j .top then
        if let some r := sctx.st.nodeOf[j]? then
          if !overriddenR.contains r && sctx.ctx.stNomCanOverride.getD r false then
            let rLab := sctx.st.labels.getD r {}
            if ll.any (fun k => !rLab.contains k) then
              overriddenR := overriddenR.insert r
              let rRep := sctx.st.rep.getD r 0
              if !claimedNew.contains i then
                claimedNew := claimedNew.insert i
                cRep := cRep.set! i rRep
                nomOverrides := nomOverrides.push (r, i)
              else
                let uTwin := cRep.size
                cRep := cRep.push rRep
                cLabels := cLabels.push cLabels[i]!
                cLabelList := cLabelList.push ll
                cOut := cOut.push cOut[i]!
                cLoops := cLoops.push cLoops[i]!
                nomOverrides := nomOverrides.push (r, uTwin)

  let mut nomDeact : Array Nat := #[]
  let mut deactSeen : Std.HashSet Nat := {}
  let mut deactQ : Array Nat := #[]
  for (r, _) in nomOverrides do
    deactQ := deactQ.push r
  let mut dh : Nat := 0
  while dh < deactQ.size do
    let cur := deactQ[dh]!
    dh := dh + 1
    for v in sctx.ctx.stNomUsers.getD cur #[] do
      if !overriddenR.contains v && !deactSeen.contains v then
        deactSeen := deactSeen.insert v
        nomDeact := nomDeact.push v
        deactQ := deactQ.push v
    for (_, p) in sctx.st.inn.getD cur #[] do
      if p != cur && sctx.satActive.getD p false && !overriddenR.contains p && !deactSeen.contains p then
        deactSeen := deactSeen.insert p
        nomDeact := nomDeact.push p
        deactQ := deactQ.push p

  return some {
    rep := cRep, labels := cLabels, labelList := cLabelList,
    out := cOut, loops := cLoops, nomOverrides, nomDeact
  }


end Sabrina.OWL2.SatGraph.Coupled
