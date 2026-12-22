import Sabrina.Procedures.Classification.HierarchyBuild
import Sabrina.Engines.Coupled.PseudoMerge
import Sabrina.Engines.Coupled.Context

/-! # Known/Possible Subsumers (`C-KP`) and Certified Proof Cache (`H-CACHE`)

Modular classification-strategy and heuristic layer for the coupled classifier:
- `harvestCKP`: exact online greedy `C-KP` witness harvesting across **all nodes** and **all
  named classes in `labelList[u]`** of `(stBase, critBase)` and `sharedModels` (not just `rep[u]`).
  Rescues classes whose own node was dropped from a shared model and bulk-refutes non-subsumers
  using minimal witness subsets (typically 1–5 nodes per class).
- `ProofCache` (`H-CACHE`): cross-wave cache of kernel-valid UNSAT proofs (`unsatPfs`),
  subsumption proofs (`subPfs`), and compact verified local models (`waveModels` + `waveIdx`).
  Reuses superclass proofs for subclasses in O(1) via `IntRefute.satTransfer` and intra-class
  transitivity via `IntRefute.choose` — all verified by `checkIntRefuteRoot` with zero kernel edits.
- `partitionCKPWaves` & `runCKPWaves`: deterministic topological wave scheduling (superclasses
  before subclasses, settled classes in Wave 0) with proved worker-count invariance
  (`runCKPWaves_workers_eq`) and polymorphic soundness (`runCKPWaves_sound`). -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification
open Sabrina.OWL2.SatGraph.Coupled

/-! ### 1. Online Greedy `C-KP` Witness Harvesting -/

private instance : Inhabited LocalGraph :=
  ⟨{ rep := #[], labels := #[], labelList := #[], out := #[], loops := #[] }⟩

/-- Result of `C-KP` harvesting across `(stBase, critBase)`, `sharedModels`, and optional
    `satSharedModels` (verified batch clean-root models over stacked `stSat`). -/
structure CKPIndex where
  baseWits : Std.HashMap Nat (Array Nat) := {}
  sharedWits : Std.HashMap Nat (Array (Nat × Nat)) := {}
  satSharedWits : Std.HashMap Nat (Array (Nat × Nat)) := {}
  settledByShared : Std.HashSet Nat := {}
  totalOpenPoss : Nat := 0
  maxOpenPoss : Nat := 0

/-- Check in O(1) whether saturation already proved `idxA ⊑ idxB`. -/
@[inline] def satAlreadySub (res : Result) (idxA idxB : Nat) : Bool :=
  match res.state.nodeOf[idxA]? with
  | some v => v < res.state.rep.size && (res.state.labels.getD v {}).contains idxB
  | none => false

/-- Two-pass online greedy `C-KP` witness harvester across `(stBase, critBase)` and `sharedModels`.
    Pass 0 harvests active `rootOkB` base nodes. Pass 1 indexes primary `g.rep[u]` nodes of
    `sharedModels` so every class starts with its minimal-label representative when present.
    Pass 2 scans ALL nodes and ALL named classes in `g.labelList[u]` of `sharedModels`, rescuing
    classes missing a primary node and greedily adding witnesses only when they strictly shrink
    the remaining possible-subsumer set `poss[k]`. -/
def harvestCKP (c : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool)
    (sharedModels : Array LocalGraph) (sig : Std.HashSet IRI)
    (satSharedModels : Array LocalGraph := #[]) : CKPIndex := Id.run do
  let nNodes := c.table.nodes.size
  let mut isNamedSig : Array Bool := Array.replicate nNodes false
  for k in [0:nNodes] do
    if let .lit b true := c.table.nodes.getD k .top then
      if sig.contains b then
        isNamedSig := isNamedSig.set! k true

  let mut baseWits : Std.HashMap Nat (Array Nat) := {}
  let mut sharedWits : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut satSharedWits : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut poss : Std.HashMap Nat (Array Nat) := {}
  let mut hasWit : Std.HashSet Nat := {}

  let initPossFromNamed := fun (k : Nat) (namedU : Array Nat) => Id.run do
    let mut ps : Array Nat := #[]
    for j in namedU do
      if j != k && !satAlreadySub res k j then
        ps := ps.push j
    return ps

  -- Pass 0: active `rootOkB` nodes in `(stBase, critBase)` (same cap as `buildBaseModelIndex`)
  let startV := if stBase.rep.size > res.state.rep.size then res.state.rep.size else 0
  if stBase.rep.size - startV ≤ 4096 then
    for v in [startV:stBase.rep.size] do
      if !critBase.getD v false && !stBase.clashed.getD v false && rootOkB c ix stBase critBase v then
        let ll := stBase.labelList.getD v #[]
        let lab := stBase.labels.getD v {}
        let mut namedV : Array Nat := #[]
        for k in ll do
          if isNamedSig.getD k false then namedV := namedV.push k
        for k in namedV do
          if !hasWit.contains k then
            hasWit := hasWit.insert k
            baseWits := baseWits.insert k #[v]
            poss := poss.insert k (initPossFromNamed k namedV)
          else
            let curP := poss.getD k #[]
            if !curP.isEmpty then
              let curW := baseWits.getD k #[]
              if curW.size < 16 && curP.any (fun j => !lab.contains j) then
                baseWits := baseWits.insert k (curW.push v)
                poss := poss.insert k (curP.filter fun j => lab.contains j)

  -- Detect hub-slice shared models once
  let mut isHubArr : Array Bool := Array.mkEmpty sharedModels.size
  for g in sharedModels do
    let isHub := g.rep.size ≥ 2 && g.rep.size ≤ 32 && g.nomOverrides.isEmpty &&
      (g.labelList.getD 0 #[]).size ≥ 64
    isHubArr := isHubArr.push isHub

  -- Pass 1: hub-slice models + primary `g.rep[u]` of normal shared models
  for mi in [0:sharedModels.size] do
    let g := sharedModels[mi]!
    if isHubArr[mi]! then
      let lab0 := g.labels.getD 0 {}
      for u in [1:g.rep.size] do
        let ll := g.labelList.getD u #[]
        let lab := g.labels.getD u {}
        let mut namedU : Array Nat := #[]
        for k in ll do
          if isNamedSig.getD k false then namedU := namedU.push k
        for k in namedU do
          if !lab0.contains k then
            if !hasWit.contains k then
              hasWit := hasWit.insert k
              sharedWits := sharedWits.insert k #[(mi, u)]
              poss := poss.insert k (initPossFromNamed k namedU)
            else
              let curP := poss.getD k #[]
              if !curP.isEmpty then
                let curW := sharedWits.getD k #[]
                if curW.size < 24 && curP.any (fun j => !lab.contains j) then
                  sharedWits := sharedWits.insert k (curW.push (mi, u))
                  poss := poss.insert k (curP.filter fun j => lab.contains j)
    else
      for u in [0:g.rep.size] do
        let k := g.rep[u]!
        if isNamedSig.getD k false && (g.labels.getD u {}).contains k then
          let lab := g.labels.getD u {}
          if !hasWit.contains k then
            let mut namedU : Array Nat := #[]
            for j in g.labelList.getD u #[] do
              if isNamedSig.getD j false then namedU := namedU.push j
            hasWit := hasWit.insert k
            sharedWits := sharedWits.insert k #[(mi, u)]
            poss := poss.insert k (initPossFromNamed k namedU)
          else
            let curP := poss.getD k #[]
            if !curP.isEmpty then
              let curW := sharedWits.getD k #[]
              if curW.size < 24 && curP.any (fun j => !lab.contains j) then
                sharedWits := sharedWits.insert k (curW.push (mi, u))
                poss := poss.insert k (curP.filter fun j => lab.contains j)

  -- Pass 2: full `C-KP` scan over ALL nodes & ALL named classes in `g.labelList[u]`
  for mi in [0:sharedModels.size] do
    if isHubArr[mi]! then continue
    let g := sharedModels[mi]!
    for u in [0:g.rep.size] do
      let ll := g.labelList.getD u #[]
      let lab := g.labels.getD u {}
      let mut namedU : Array Nat := #[]
      for k in ll do
        if isNamedSig.getD k false then namedU := namedU.push k
      for k in namedU do
        if !hasWit.contains k then
          hasWit := hasWit.insert k
          sharedWits := sharedWits.insert k #[(mi, u)]
          poss := poss.insert k (initPossFromNamed k namedU)
        else
          let curP := poss.getD k #[]
          if !curP.isEmpty then
            let curW := sharedWits.getD k #[]
            if curW.size < 24 && curP.any (fun j => !lab.contains j) then
              sharedWits := sharedWits.insert k (curW.push (mi, u))
              poss := poss.insert k (curP.filter fun j => lab.contains j)

  -- Pass 3: full `C-KP` scan over `satSharedModels` (isolated zero-incoming-edge clean-root batches!)
  for mi in [0:satSharedModels.size] do
    let g := satSharedModels[mi]!
    for u in [0:g.rep.size] do
      let ll := g.labelList.getD u #[]
      let lab := g.labels.getD u {}
      let mut namedU : Array Nat := #[]
      for k in ll do
        if isNamedSig.getD k false then namedU := namedU.push k
      for k in namedU do
        if !hasWit.contains k then
          hasWit := hasWit.insert k
          satSharedWits := satSharedWits.insert k #[(mi, u)]
          poss := poss.insert k (initPossFromNamed k namedU)
        else
          let curP := poss.getD k #[]
          if !curP.isEmpty then
            let curW := satSharedWits.getD k #[]
            if curW.size < 24 && curP.any (fun j => !lab.contains j) then
              satSharedWits := satSharedWits.insert k (curW.push (mi, u))
              poss := poss.insert k (curP.filter fun j => lab.contains j)

  -- Any class with a witness and zero surviving possible subsumers is completely settled.
  let mut settledByShared : Std.HashSet Nat := {}
  let mut totalOpenPoss : Nat := 0
  let mut maxOpenPoss : Nat := 0
  for (k, ps) in poss do
    if ps.isEmpty && hasWit.contains k then
      settledByShared := settledByShared.insert k
    else
      totalOpenPoss := totalOpenPoss + ps.size
      if ps.size > maxOpenPoss then maxOpenPoss := ps.size

  return { baseWits, sharedWits, satSharedWits, settledByShared, totalOpenPoss, maxOpenPoss }

/-! ### 2. Certified Proof & Cross-Wave Model Cache (`H-CACHE` + cross-wave `C-KP`) -/

/-- Cross-wave cache of verified UNSAT proofs, verified subsumption proofs, and compact
    verified local models (with an inverted class index for O(1) cross-class `C-KP` reuse). -/
structure ProofCache where
  unsatPfs : Std.HashMap Nat IntRefute := {}
  subPfs : Std.HashMap (Nat × Nat) IntRefute := {}
  waveModels : Array LocalGraph := #[]
  waveIdx : Std.HashMap Nat (Array (Nat × Nat)) := {}

/-- Check `H-CACHE` for a certified UNSAT proof of `idxA`: either direct hit or inherited from
    any saturation superclass `sup ∈ res.state.labelList[nodeOf[idxA]]` via `IntRefute.satTransfer`. -/
def ProofCache.lookupUnsat (c : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (pc : ProofCache) (idxA : Nat) : Option IntRefute := Id.run do
  if pc.unsatPfs.isEmpty then return none
  if let some pf := pc.unsatPfs[idxA]? then
    if checkIntRefuteRoot c ix res.state #[idxA] pf then return some pf
  if let some vA := res.state.nodeOf[idxA]? then
    if vA < res.state.rep.size then
      for sup in res.state.labelList.getD vA #[] do
        if sup != idxA then
          if let some pfSup := pc.unsatPfs[sup]? then
            let pf := IntRefute.satTransfer 0 idxA #[sup] pfSup
            if checkIntRefuteRoot c ix res.state #[idxA] pf then
              return some pf
  return none

/-- Check `H-CACHE` for a certified subsumption proof of `idxA ⊑ idxB` (`#[idxA, idxNotB]`):
    1. Direct cache hit `pc.subPfs[(idxA, idxB)]`.
    2. Superclass inheritance via `satTransfer`: `idxA ⊑ sup` (saturation) + `sup ⊑ idxB` (`pc.subPfs`).
    3. Intra-class transitivity via `choose`: `idxA ⊑ idxC` (already proved in `localSubs`) +
       `idxC ⊑ idxB` (saturation or `pc.subPfs`). -/
def ProofCache.lookupSub (c : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (pc : ProofCache) (idxA idxB idxNotB : Nat)
    (localSubs : Array (Nat × Nat × IntRefute)) : Option IntRefute := Id.run do
  -- 1. Direct cache hit
  if let some pf := pc.subPfs[(idxA, idxB)]? then
    if checkIntRefuteRoot c ix res.state #[idxA, idxNotB] pf then return some pf
  -- 2. Superclass inheritance via `satTransfer`
  if !pc.subPfs.isEmpty then
    if let some vA := res.state.nodeOf[idxA]? then
      if vA < res.state.rep.size then
        for sup in res.state.labelList.getD vA #[] do
          if sup != idxA then
            if let some pfSup := pc.subPfs[(sup, idxB)]? then
              let pf := IntRefute.satTransfer 0 idxA #[sup] pfSup
              if checkIntRefuteRoot c ix res.state #[idxA, idxNotB] pf then
                return some pf
  -- 3. Intra-class transitivity via `choose`
  for (idxC, idxNotC, pfAC) in localSubs do
    if satAlreadySub res idxC idxB then
      let pf := IntRefute.choose 0 idxC idxNotC
        (IntRefute.satTransfer 0 idxC #[idxB] (.clashDual 0 idxB idxNotB)) pfAC
      if checkIntRefuteRoot c ix res.state #[idxA, idxNotB] pf then
        return some pf
    else if let some pfCB := pc.subPfs[(idxC, idxB)]? then
      let pf := IntRefute.choose 0 idxC idxNotC pfCB pfAC
      if checkIntRefuteRoot c ix res.state #[idxA, idxNotB] pf then
        return some pf
  return none

/-- Find a first SAT witness for `idxA` from `pc.waveModels`, rerooted to node 0.
    Always verifies the rerooted graph with `checkLocalModel` against `sctx` because swapping
    a non-root node `u ≠ 0` to root `0` disallows predecessor witnessing (`PredSome`), and
    because `solveBase` may query a `ProofCache` populated against a stacked `stSat`.
    Every label of the witness that saturation did not derive is a candidate superclass to refute,
    so a witness with more than `maxLabels` labels is worse than a search for `idxA` itself. -/
def ProofCache.findSatWitness (c : CoreTBox p) (sctx : CoupledSearchCtx)
    (pc : ProofCache) (idxA maxLabels : Nat) : Option LocalGraph := Id.run do
  for (wmi, u) in pc.waveIdx.getD idxA #[] do
    if let some g := pc.waveModels[wmi]? then
      if u < g.rep.size && (g.labels.getD u {}).contains idxA &&
          (g.labelList.getD u #[]).size ≤ maxLabels then
        let gR := rerootLocalGraph g u
        if checkLocalModel c sctx.ix sctx.st sctx.crit sctx.ctx gR then
          return some gR
  return none

/-- Harvest rerooted models from `pc.waveModels` that strictly refute open candidates of `idxA`
    and pass `checkLocalModel` against `sctx`. -/
def ProofCache.harvestWaveCands (c : CoreTBox p) (sctx : CoupledSearchCtx)
    (pc : ProofCache) (idxA : Nat) (openCands : Array (IRI × Nat)) : Array LocalGraph := Id.run do
  if openCands.isEmpty then return #[]
  let entries := pc.waveIdx.getD idxA #[]
  if entries.isEmpty then return #[]
  let mut rem := openCands
  let mut out : Array LocalGraph := #[]
  for (wmi, u) in entries do
    if rem.isEmpty || out.size ≥ 8 then break
    if let some g := pc.waveModels[wmi]? then
      if u < g.rep.size then
        let labU := g.labels.getD u {}
        if labU.contains idxA && rem.any (fun bj => !labU.contains bj.2) then
          let gR := rerootLocalGraph g u
          if checkLocalModel c sctx.ix sctx.st sctx.crit sctx.ctx gR then
            out := out.push gR
            rem := rem.filter fun bj => labU.contains bj.2
  return out

/-- Deterministically absorb newly discovered proofs and compact models into `ProofCache`. -/
def ProofCache.absorb (c : CoreTBox p) (sig : Std.HashSet IRI) (pc : ProofCache)
    (newUnsats : Array (Nat × IntRefute))
    (newSubs : Array (Nat × Nat × IntRefute))
    (newModels : Array LocalGraph) : ProofCache := Id.run do
  let mut unsatPfs := pc.unsatPfs
  for (idxA, pf) in newUnsats do
    if unsatPfs.size ≥ 2048 then break
    if !unsatPfs.contains idxA then
      unsatPfs := unsatPfs.insert idxA pf
  let mut subPfs := pc.subPfs
  for (idxA, idxB, pf) in newSubs do
    if subPfs.size ≥ 4096 then break
    if !subPfs.contains (idxA, idxB) then
      subPfs := subPfs.insert (idxA, idxB) pf
  let mut waveModels := pc.waveModels
  let mut waveIdx := pc.waveIdx
  for g in newModels do
    if waveModels.size ≥ 256 then break
    if g.rep.size == 0 || g.rep.size > 64 then continue
    let wmi := waveModels.size
    waveModels := waveModels.push g
    for u in [0:g.rep.size] do
      for k in g.labelList.getD u #[] do
        if let .lit b true := c.table.nodes.getD k .top then
          if sig.contains b then
            let cur := waveIdx.getD k #[]
            if cur.size < 16 then
              waveIdx := waveIdx.insert k (cur.push (wmi, u))
  return { unsatPfs, subPfs, waveModels, waveIdx }

/-! ### 3. Deterministic Topological Wave Partitioning & Polymorphic Wave Runner -/

/-- Partition `namedClasses` into deterministic hybrid `C-KP` + `H-CACHE` waves:
    - Wave 0: all classes already settled (`isFast a == true`).
    - Wave 1: 32 shallowest superclasses (seeding `H-CACHE` UNSAT/subsumption proofs for
      subclasses) + 96 deepest leaf subclasses (seeding `C-KP` models that carry 20–80 ancestor
      classes each, refuting open candidates across the hierarchy!).
    - Waves 2..4: remaining classes ordered deepest-first (`[384, 1024, rest]`). -/
def partitionCKPWaves (c : CoreTBox p) (res : Result) (namedClasses : List IRI)
    (isFast : IRI → Bool) : List (List IRI) := Id.run do
  let mut fast : Array IRI := #[]
  let mut slow : Array (Nat × Nat × IRI) := #[]
  let mut pos : Nat := 0
  for a in namedClasses do
    if isFast a then
      fast := fast.push a
    else
      let deg := match c.table.lookup (.lit a true) with
        | some idx => match res.state.nodeOf[idx]? with
          | some v => (res.state.labelList.getD v #[]).size
          | none => 0
        | none => 0
      slow := slow.push (deg, pos, a)
    pos := pos + 1
  let mut waves : List (List IRI) := []
  if !slow.isEmpty then
    if slow.size ≤ 128 then
      waves := [slow.toList.map (·.2.2)]
    else
      -- Sort ascending by saturation label size: front = shallowest superclasses, back = deepest leaves.
      let sorted := slow.qsort fun x y =>
        x.1 < y.1 || (x.1 == y.1 && x.2.1 < y.2.1)
      let allAsc := sorted.map (·.2.2)
      let n := allAsc.size
      let topK := min 32 (n / 4)
      let topSlice := allAsc.extract 0 topK
      -- Reverse the remaining elements so deepest leaves come FIRST for bottom-up `C-KP` harvesting.
      let rem := (allAsc.extract topK n).reverse
      let m := rem.size
      let b1 := min 96 m
      let b2 := min (b1 + 384) m
      let b3 := min (b2 + 1024) m
      let mut revWaves : List (List IRI) := []
      if b3 < m then revWaves := (rem.extract b3 m).toList :: revWaves
      if b2 < b3 then revWaves := (rem.extract b2 b3).toList :: revWaves
      if b1 < b2 then revWaves := (rem.extract b1 b2).toList :: revWaves
      let w1 := topSlice ++ rem.extract 0 b1
      if !w1.isEmpty then revWaves := w1.toList :: revWaves
      waves := revWaves
  if !fast.isEmpty then
    waves := fast.toList :: waves
  return waves

/-- Execute waves deterministically using `mapParallel numWorkers`. Each wave calls
    `solveVerify state a = (verifiedOut?, payload)` in parallel, folds every `some out` into
    the verified `HashMap`, and updates `state` via `absorbWave state results` between waves.
    Preserves worker-count invariance (`runCKPWaves_workers_eq`) and soundness (`runCKPWaves_sound`). -/
def runCKPWaves {S Out Pay : Type} (numWorkers tpw : Nat)
    (solveVerify : S → IRI → Option Out × Pay)
    (absorbWave : S → List (IRI × (Option Out × Pay)) → S)
    (waves : List (List IRI)) (state : S) (acc : Std.HashMap IRI Out) :
    Std.HashMap IRI Out :=
  match waves with
  | [] => acc
  | w :: rest =>
    let results := mapParallel numWorkers (fun a => (a, solveVerify state a)) w tpw
    let acc' := results.foldl (init := acc) fun m ap =>
      match ap.2.1 with
      | some out => m.insert ap.1 out
      | none => m
    let state' := absorbWave state results
    runCKPWaves numWorkers tpw solveVerify absorbWave rest state' acc'

theorem runCKPWaves_workers_eq {S Out Pay : Type} (numWorkers tpw : Nat)
    (solveVerify : S → IRI → Option Out × Pay)
    (absorbWave : S → List (IRI × (Option Out × Pay)) → S)
    (waves : List (List IRI)) (state : S) (acc : Std.HashMap IRI Out) :
    runCKPWaves numWorkers tpw solveVerify absorbWave waves state acc =
      runCKPWaves 1 tpw solveVerify absorbWave waves state acc := by
  induction waves generalizing state acc with
  | nil => rfl
  | cons w rest ih =>
    unfold runCKPWaves
    simp only [mapParallel_eq]
    exact ih _ _

private theorem foldl_insert_sound {Out Pay : Type} {P : IRI → Out → Prop}
    (results : List (IRI × (Option Out × Pay))) (init : Std.HashMap IRI Out)
    (hinit : ∀ a out, init[a]? = some out → P a out)
    (hres : ∀ r ∈ results, ∀ out, r.2.1 = some out → P r.1 out) :
    ∀ a out,
      (results.foldl (init := init) fun m ap =>
        match ap.2.1 with | some o => m.insert ap.1 o | none => m)[a]? = some out →
      P a out := by
  induction results generalizing init with
  | nil => exact hinit
  | cons r rest ih =>
    intro a out hget
    simp only [List.foldl_cons] at hget
    apply ih _ _ (fun x hx => hres x (List.mem_cons_of_mem r hx)) a out hget
    intro x o hx
    cases hr : r.2.1 with
    | none =>
      rw [hr] at hx
      exact hinit x o hx
    | some o0 =>
      rw [hr] at hx
      rw [Std.HashMap.getElem?_insert] at hx
      by_cases hrx : (r.1 == x) = true
      · rw [hrx] at hx; simp only [↓reduceIte, Option.some.injEq] at hx
        subst hx
        rw [← beq_iff_eq.mp hrx]
        exact hres r List.mem_cons_self o0 hr
      · rw [Bool.eq_false_iff.mpr hrx] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
        exact hinit x o hx

theorem runCKPWaves_sound {S Out Pay : Type} {P : IRI → Out → Prop}
    (numWorkers tpw : Nat)
    (solveVerify : S → IRI → Option Out × Pay)
    (absorbWave : S → List (IRI × (Option Out × Pay)) → S)
    (hsolve : ∀ st a out, (solveVerify st a).1 = some out → P a out)
    (waves : List (List IRI)) (state : S) (acc : Std.HashMap IRI Out)
    (hacc : ∀ a out, acc[a]? = some out → P a out) :
    ∀ a out, (runCKPWaves numWorkers tpw solveVerify absorbWave waves state acc)[a]? = some out →
      P a out := by
  induction waves generalizing state acc with
  | nil => exact hacc
  | cons w rest ih =>
    unfold runCKPWaves
    rw [mapParallel_eq]
    apply ih
    apply foldl_insert_sound _ _ hacc
    intro r hr out hout
    rw [List.mem_map] at hr
    obtain ⟨a, _, rfl⟩ := hr
    exact hsolve state a out hout

end Sabrina.OWL2.Classifiers
