import Sabrina.Calculi.Saturation.Horn.Canonical.UnravelModel

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

/-! ### 5. Fast Canonical Model Builder (`buildCBCanonicalModel`) -/

def dedupSortNat (xs : Array Nat) : Array Nat := Id.run do
  if xs.size ≤ 1 then return xs
  -- `mergeSort`: `qsort` is quadratic when many keys are equal.
  let sorted := xs.mergeSort (· ≤ ·)
  let mut out : Array Nat := Array.mkEmpty sorted.size
  let mut prev : Nat := sorted[0]!
  out := out.push prev
  for i in [1:sorted.size] do
    let v := sorted[i]!
    if v != prev then
      out := out.push v
      prev := v
  return out

/-- Map key for the copy of the witness of `y` kept for oriented role `r` (see
    `buildCBCanonicalModel`'s `split`). The separators never occur in an IRI. -/
def roleWitnessKey (y : IRI) (r : IRI × Bool) : IRI :=
  y ++ "\u0000" ++ r.1 ++ (if r.2 then "\u0000-" else "\u0000+")

/-- Construct a `CBCanonicalModel` from `(o, norm, cert)` using live contexts as domain nodes
    and maximal derived role links closed under the RBox of `o`. -/
def buildCBCanonicalModel (o : Ontology) (norm : NormResult) (cert : CBCert)
    (split : Std.HashSet (IRI × Bool) := {}) :
    CBCanonicalModel × Std.HashMap IRI Nat := Id.run do
  let nCtx := cert.contexts.size
  -- Build per-context derived class sets
  let mut ctxDerived : Array (Std.HashSet Nat) := Array.replicate nCtx {}
  for sf in cert.subFacts do
    if sf.h < nCtx then
      ctxDerived := ctxDerived.modify sf.h (·.insert sf.c)

  -- Map live contexts (not deriving `1 = owl:Nothing`) to dense node IDs `0 .. numLive - 1`
  let mut oldToNew : Array (Option Nat) := Array.replicate nCtx none
  let mut newToOld : Array Nat := #[]
  for h in [0:nCtx] do
    if !(ctxDerived[h]!).contains 1 then
      let nid := newToOld.size
      oldToNew := oldToNew.set! h (some nid)
      newToOld := newToOld.push h

  let numBase := newToOld.size
  if numBase == 0 then
    return ({ numNodes := 0, nodeClasses := #[], outAdj := #[], inAdj := #[] }, {})

  -- Drop links superseded by a stronger live `allProp` or `siblingMerge` link so canonical
  -- models never retain stale weak targets lacking universal / functional deductions.
  let mut superseded : Array Bool := Array.replicate cert.linkFacts.size false
  for lf in cert.linkFacts do
    if lf.h < nCtx && lf.k < nCtx && (oldToNew[lf.h]!).isSome && (oldToNew[lf.k]!).isSome then
      match lf.just with
      | .allProp prevIdx _ =>
        if prevIdx < superseded.size then superseded := superseded.set! prevIdx true
      | .siblingMerge _ _ l1Idx _ _ l2Idx _ _ =>
        if l1Idx < superseded.size then superseded := superseded.set! l1Idx true
        if l2Idx < superseded.size && cert.linkFacts[l2Idx]!.r == lf.r then
          superseded := superseded.set! l2Idx true
      | _ => pure ()

  -- Group live non-superseded links by `(h, r)` for single-step roles
  let mut linksByHR : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for lIdx in [0:cert.linkFacts.size] do
    if superseded[lIdx]! then continue
    let lf := cert.linkFacts[lIdx]!
    if lf.h < nCtx && lf.k < nCtx then
      if (oldToNew[lf.h]!).isSome && (oldToNew[lf.k]!).isSome then
        match norm.table.roles[lf.r]? with
        | some [op] =>
          let iri := match op with | .named p => p | .inverse p => p
          if iri != topObjectProperty && iri != bottomObjectProperty then
            linksByHR := linksByHR.alter (lf.h, lf.r) (fun o => some ((o.getD #[]).push lf.k))
        | _ => pure ()

  -- Precompute functional superroles `funcSups[r]` and inverse-functional superroles `invFuncSups[r]`
  -- from `cert.roleFacts` and all functional / `maxOne` axioms in `norm.axioms` / `o`.
  let nRoles := norm.table.roles.size
  let mut isFuncRole : Array Bool := Array.replicate nRoles false
  let mut hasAnyFunc : Bool := false
  for ax in norm.axioms do
    if let .maxOne _ s _ := ax then
      if s < nRoles then
        isFuncRole := isFuncRole.set! s true
        hasAnyFunc := true
  let mut funcSups : Array (Array Nat) := Array.replicate nRoles #[]
  if hasAnyFunc then
    for rf in cert.roleFacts do
      if rf.r < nRoles && rf.s < nRoles && isFuncRole[rf.s]! then
        if !(funcSups[rf.r]!).contains rf.s then
          funcSups := funcSups.modify rf.r (·.push rf.s)
  let mut invFuncSups : Array (Array Nat) := Array.replicate nRoles #[]
  if hasAnyFunc then
    for r in [0:nRoles] do
      let ri := invRole r
      if ri < nRoles then
        invFuncSups := invFuncSups.set! r funcSups[ri]!

  -- Keep only maximal target contexts per `(h, r)` for functional roles, and group outgoing links
  -- of `h` into functional-conflict bundles `(roles : Array Nat, k : Nat)` so all subroles of the
  -- same functional superrole share ONE single target witness.
  let mut chosenByH : Std.HashMap Nat (Array (Array Nat × Nat)) := {}
  let mut rawByH : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for ((h, r), ksRaw) in linksByHR.toList do
    if (oldToNew[h]!).isSome then
      let ks := dedupSortNat ksRaw
      let chosenKs :=
        if r < nRoles && !(funcSups[r]!).isEmpty && ks.size > 1 && ks.size ≤ 256 then
          ks.filter fun k =>
            !(ks.any fun k' =>
              k' != k &&
              (cert.contexts[k]!.all fun e => (ctxDerived[k']!).contains e) &&
              (!(cert.contexts[k']!.all fun e => (ctxDerived[k]!).contains e) || k < k'))
        else ks
      for k in chosenKs do
        if (oldToNew[k]!).isSome then
          rawByH := rawByH.alter h (fun o => some ((o.getD #[]).push (r, k)))

  for (h, rks) in rawByH.toList do
    let mut nonFunc : Array (Array Nat × Nat) := #[]
    let mut funcItems : Array (Nat × Nat) := #[]
    for (r, k) in rks do
      if r < nRoles && !(funcSups[r]!).isEmpty then
        funcItems := funcItems.push (r, k)
      else
        nonFunc := nonFunc.push (#[r], k)
    if funcItems.isEmpty then
      chosenByH := chosenByH.insert h nonFunc
    else
      -- Union-find / component grouping on `funcItems` sharing any functional superrole `f`
      let m := funcItems.size
      let mut used : Array Bool := Array.replicate m false
      let mut bundles := nonFunc
      for i in [0:m] do
        if used[i]! then continue
        used := used.set! i true
        let mut compIdxs : Array Nat := #[i]
        let mut compFuncs : Std.HashSet Nat := {}
        for f in funcSups[funcItems[i]!.1]! do compFuncs := compFuncs.insert f
        let mut grew := true
        while grew do
          grew := false
          for j in [0:m] do
            if !used[j]! then
              let rj := funcItems[j]!.1
              if (funcSups[rj]!).any (fun f => compFuncs.contains f) then
                used := used.set! j true
                compIdxs := compIdxs.push j
                for f in funcSups[rj]! do compFuncs := compFuncs.insert f
                grew := true
        -- Pick the maximal target context `kBest` in this functional component
        let mut kBest := funcItems[i]!.2
        let mut bestSz := (ctxDerived[kBest]!).size
        let mut roles : Array Nat := #[]
        for idx in compIdxs do
          let (r, k) := funcItems[idx]!
          if !roles.contains r then roles := roles.push r
          let sz := (ctxDerived[k]!).size
          if sz > bestSz || (sz == bestSz && k > kBest) then
            kBest := k; bestSz := sz
        bundles := bundles.push (roles, kBest)
      chosenByH := chosenByH.insert h bundles

  -- Track which base contexts have their own outgoing functional links (so inverse-functional
  -- incoming edges do not hijack a base node's own functional slot).
  let mut ctxHasOutFunc : Array (Std.HashSet Nat) := Array.replicate nCtx {}
  if hasAnyFunc then
    for (h, bundles) in chosenByH.toList do
      let mut fs : Std.HashSet Nat := {}
      for (rs, _) in bundles do
        for r in rs do
          for f in funcSups[r]! do fs := fs.insert f
      if !fs.isEmpty then
        ctxHasOutFunc := ctxHasOutFunc.set! h fs

  let splitIdx : Std.HashSet Nat := Id.run do
    let mut out : Std.HashSet Nat := {}
    if split.isEmpty then return out
    for r in [0:nRoles] do
      if let some [op] := norm.table.roles[r]? then
        let key := match op with | .named q => (q, false) | .inverse q => (q, true)
        if split.contains key then out := out.insert r
    return out
  let maxNodes := numBase * 8 + 1024
  let mut origin : Array Nat := newToOld
  let mut copyOf : Std.HashMap (Nat × Nat) Nat := {}
  let mut funcTarget : Array (Std.HashMap Nat Nat) := Array.replicate numBase {}
  let mut linkEdges : Array (Nat × Nat × Nat) := #[]
  let mut qi := 0
  while qi < origin.size do
    let u := qi
    qi := qi + 1
    for (rs, k) in chosenByH.getD (origin[u]!) #[] do
      -- Check if `u` already has an assigned neighbor along any functional superrole `f ∈ funcSups[rs]`
      let mut forcedV? : Option Nat := none
      if hasAnyFunc then
        let uMap := funcTarget[u]!
        for r in rs do
          for f in funcSups[r]! do
            if let some w := uMap[f]? then
              forcedV? := some w
              break
          if forcedV?.isSome then break
      let v ← do
        match forcedV? with
        | some w => pure w
        | none =>
          let shared := (oldToNew[k]!).getD 0
          let mut cand := shared
          if rs.size == 1 && splitIdx.contains rs[0]! then
            let r0 := rs[0]!
            if let some c := copyOf[(k, r0)]? then
              cand := c
            else if origin.size < maxNodes then
              cand := origin.size
              origin := origin.push k
              funcTarget := funcTarget.push {}
              copyOf := copyOf.insert (k, r0) cand
          else if hasAnyFunc then
            -- Check if `cand` has an inverse-functional conflict (already has a different `f'`-neighbor
            -- or is a base node with its own outgoing `f'`-link).
            let mut needFresh := false
            let candMap := funcTarget[cand]!
            let candOwnFuncs := if cand < numBase then ctxHasOutFunc[k]! else {}
            for r in rs do
              for f' in invFuncSups[r]! do
                match candMap[f']? with
                | some w => if w != u then needFresh := true
                | none => if candOwnFuncs.contains f' then needFresh := true
              if needFresh then break
            if needFresh && origin.size < maxNodes then
              cand := origin.size
              origin := origin.push k
              funcTarget := funcTarget.push {}
          pure cand
      if hasAnyFunc then
        for r in rs do
          for f in funcSups[r]! do
            funcTarget := funcTarget.modify u (·.insert f v)
          for f' in invFuncSups[r]! do
            funcTarget := funcTarget.modify v (·.insert f' u)
      for r in rs do
        linkEdges := linkEdges.push (r, u, v)

  -- Populate `nodeClasses`, `clsNodes` (strictly ascending by construction), and singleton witnesses
  let numNodes := origin.size
  let mut nodeClasses : Array (Std.HashSet IRI) := Array.replicate numNodes {}
  let mut clsNodes : Std.HashMap IRI (Array Nat) := {}
  let mut witnessNode : Std.HashMap IRI Nat := {}
  for nid in [0:numNodes] do
    let h := origin[nid]!
    let mut clsSet : Std.HashSet IRI := {}
    for c in ctxDerived[h]! do
      if let some (.named iri) := norm.table.classes[c]? then
        if iri != thing && iri != nothing && !clsSet.contains iri then
          clsSet := clsSet.insert iri
          clsNodes := clsNodes.alter iri (fun o => some ((o.getD #[]).push nid))
    nodeClasses := nodeClasses.set! nid clsSet
    let ctx := cert.contexts[h]!
    if ctx.size == 1 && nid < numBase then
      if let some (.named iri) := norm.table.classes[ctx[0]!]? then
        if iri != thing && iri != nothing then
          witnessNode := witnessNode.insert iri nid

  for ((k, r), v) in copyOf.toList do
    let ctx := cert.contexts[k]!
    if ctx.size == 1 then
      if let (some (.named iri), some [op]) := (norm.table.classes[ctx[0]!]?, norm.table.roles[r]?) then
        let key := match op with | .named q => (q, false) | .inverse q => (q, true)
        witnessNode := witnessNode.insert (roleWitnessKey iri key) v

  let mut edgeSet : Std.HashSet (IRI × Nat × Nat) := {}
  let mut outAdj : Array (Std.HashMap IRI (Array Nat)) := Array.replicate numNodes {}
  let mut inAdj : Array (Std.HashMap IRI (Array Nat)) := Array.replicate numNodes {}
  let mut activeOut : Std.HashMap IRI (Array Nat) := {}
  let mut activeIn : Std.HashMap IRI (Array Nat) := {}

  let addEdge := fun (p : IRI) (u v : Nat)
      (edgeSet : Std.HashSet (IRI × Nat × Nat))
      (outAdj inAdj : Array (Std.HashMap IRI (Array Nat)))
      (activeOut activeIn : Std.HashMap IRI (Array Nat)) =>
    if p == topObjectProperty || p == bottomObjectProperty || edgeSet.contains (p, u, v) then
      (edgeSet, outAdj, inAdj, activeOut, activeIn)
    else
      let es' := edgeSet.insert (p, u, v)
      let hadOut := (outAdj[u]!).contains p
      let hadIn := (inAdj[v]!).contains p
      let oa' := outAdj.modify u fun m => m.alter p (fun o => some ((o.getD #[]).push v))
      let ia' := inAdj.modify v fun m => m.alter p (fun o => some ((o.getD #[]).push u))
      let ao' := if hadOut then activeOut else activeOut.alter p (fun o => some ((o.getD #[]).push u))
      let ai' := if hadIn then activeIn else activeIn.alter p (fun o => some ((o.getD #[]).push v))
      (es', oa', ia', ao', ai')

  for (r, u, v) in linkEdges do
    if let some [op] := norm.table.roles[r]? then
      match op with
      | .named p =>
        (edgeSet, outAdj, inAdj, activeOut, activeIn) :=
          addEdge p u v edgeSet outAdj inAdj activeOut activeIn
      | .inverse p =>
        (edgeSet, outAdj, inAdj, activeOut, activeIn) :=
          addEdge p v u edgeSet outAdj inAdj activeOut activeIn

  -- Add self-loops for `SubClassOf(C, ObjectHasSelf r)` / `EquivalentClasses([C, ObjectHasSelf r])`
  for ax in o do
    let selfPairs : List (IRI × ObjectProperty) := match ax with
      | .subClassOf (.named c) (.objectSelf r) => [(c, r)]
      | .equivalentClasses [.named c, .objectSelf r]
      | .equivalentClasses [.objectSelf r, .named c] => [(c, r)]
      | _ => []
    for (c, r) in selfPairs do
      let p := Profile.objPropIRI r
      for u in clsNodes.getD c #[] do
        (edgeSet, outAdj, inAdj, activeOut, activeIn) :=
          addEdge p u u edgeSet outAdj inAdj activeOut activeIn

  -- Close edges under RBox axioms of `o` (iterating only active role nodes, with per-role cap
  -- so dense symmetric/chain cliques never blow up the untrusted canonical model builder)
  let mut rSub : List (ObjectProperty × ObjectProperty) := []
  let mut rChains : List (List ObjectProperty × ObjectProperty) := []
  let mut rRefl : List ObjectProperty := []
  for ax in o do
    match ax with
    | .subObjectProperty r s => rSub := (r, s) :: rSub
    | .equivalentObjectProperties rs =>
      match rs with
      | [] | [_] => pure ()
      | r0 :: rest =>
        for r in rest do
          rSub := (r0, r) :: (r, r0) :: rSub
    | .inverseObjectProperties r s =>
      rSub := (r, s.converse) :: (s, r.converse) :: rSub
    | .symmetricObjectProperty r =>
      rSub := (r, r.converse) :: rSub
    | .transitiveObjectProperty r =>
      rChains := ([r, r], r) :: rChains
    | .subObjectPropertyChain rs s =>
      match rs with
      | [] => rRefl := s :: rRefl
      | [r] => rSub := (r, s) :: rSub
      | _ => rChains := (rs, s) :: rChains
    | .reflexiveObjectProperty r => rRefl := r :: rRefl
    | _ => pure ()

  for r in rRefl do
    match r with
    | .named p | .inverse p =>
      for u in [0:numNodes] do
        (edgeSet, outAdj, inAdj, activeOut, activeIn) :=
          addEdge p u u edgeSet outAdj inAdj activeOut activeIn

  let maxEdgesPerRole : Nat := 250000
  let maxTotalEdges : Nat := 1500000
  let mut roleEdgeCnt : Std.HashMap IRI Nat := {}
  let mut cappedRoles : Std.HashSet IRI := {}
  for (p, _, _) in edgeSet do
    roleEdgeCnt := roleEdgeCnt.insert p (roleEdgeCnt.getD p 0 + 1)

  let addEdgeCapped := fun (p : IRI) (u v : Nat)
      (edgeSet : Std.HashSet (IRI × Nat × Nat))
      (roleEdgeCnt : Std.HashMap IRI Nat)
      (cappedRoles : Std.HashSet IRI)
      (outAdj inAdj : Array (Std.HashMap IRI (Array Nat)))
      (activeOut activeIn : Std.HashMap IRI (Array Nat)) =>
    if edgeSet.size >= maxTotalEdges || cappedRoles.contains p ||
        p == topObjectProperty || p == bottomObjectProperty || edgeSet.contains (p, u, v) then
      (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn)
    else
      let cnt := roleEdgeCnt.getD p 0 + 1
      if cnt > maxEdgesPerRole then
        (edgeSet, roleEdgeCnt, cappedRoles.insert p, outAdj, inAdj, activeOut, activeIn)
      else
        let (es', oa', ia', ao', ai') := addEdge p u v edgeSet outAdj inAdj activeOut activeIn
        (es', roleEdgeCnt.insert p cnt, cappedRoles, oa', ia', ao', ai')

  let mut changed := !rSub.isEmpty || !rChains.isEmpty
  let mut rounds : Nat := 0
  while changed && rounds < 16 && edgeSet.size < maxTotalEdges do
    changed := false
    rounds := rounds + 1
    let beforeSz := edgeSet.size
    for (r, s) in rSub do
      let sp := Profile.objPropIRI s
      if cappedRoles.contains sp || edgeSet.size >= maxTotalEdges then continue
      match r with
      | .named pr =>
        for u in activeOut.getD pr #[] do
          if cappedRoles.contains sp || edgeSet.size >= maxTotalEdges then break
          for v in (outAdj[u]!).getD pr #[] do
            match s with
            | .named ps =>
              (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                addEdgeCapped ps u v edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
            | .inverse ps =>
              (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                addEdgeCapped ps v u edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
      | .inverse pr =>
        for u in activeIn.getD pr #[] do
          if cappedRoles.contains sp || edgeSet.size >= maxTotalEdges then break
          for v in (inAdj[u]!).getD pr #[] do
            match s with
            | .named ps =>
              (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                addEdgeCapped ps u v edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
            | .inverse ps =>
              (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                addEdgeCapped ps v u edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
    for (rs, s) in rChains do
      let sp := Profile.objPropIRI s
      if cappedRoles.contains sp || edgeSet.size >= maxTotalEdges then continue
      match rs with
      | [] => pure ()
      | r0 :: _ =>
        let startNodes : Array Nat := match r0 with
          | .named p0 => activeOut.getD p0 #[]
          | .inverse p0 => activeIn.getD p0 #[]
        for u in startNodes do
          if cappedRoles.contains sp || edgeSet.size >= maxTotalEdges then break
          let mut frontier : Array Nat := #[u]
          for step in rs do
            let mut nextF : Array Nat := #[]
            let mut seenF : Std.HashSet Nat := {}
            for cur in frontier do
              let nbrs : Array Nat := match step with
                | .named p => (outAdj[cur]!).getD p #[]
                | .inverse p => (inAdj[cur]!).getD p #[]
              for nxt in nbrs do
                if !seenF.contains nxt then
                  seenF := seenF.insert nxt
                  nextF := nextF.push nxt
            frontier := nextF
            if frontier.isEmpty then break
          for v in frontier do
            match s with
            | .named ps =>
              (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                addEdgeCapped ps u v edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
            | .inverse ps =>
              (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                addEdgeCapped ps v u edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
    if edgeSet.size > beforeSz then changed := true

  -- Strictly sort and deduplicate all adjacency lists and role source indices
  for u in [0:numNodes] do
    let mut om : Std.HashMap IRI (Array Nat) := {}
    for (r, ys) in (outAdj[u]!).toList do
      om := om.insert r (dedupSortNat ys)
    outAdj := outAdj.set! u om
    let mut im : Std.HashMap IRI (Array Nat) := {}
    for (r, ys) in (inAdj[u]!).toList do
      im := im.insert r (dedupSortNat ys)
    inAdj := inAdj.set! u im

  let mut roleOutNodes : Std.HashMap IRI (Array Nat) := {}
  for (p, us) in activeOut.toList do
    roleOutNodes := roleOutNodes.insert p (dedupSortNat us)
  let mut roleInNodes : Std.HashMap IRI (Array Nat) := {}
  for (p, vs) in activeIn.toList do
    roleInNodes := roleInNodes.insert p (dedupSortNat vs)

  return ({ numNodes := numNodes, nodeClasses := nodeClasses, outAdj := outAdj, inAdj := inAdj,
            clsNodes := clsNodes, roleOutNodes := roleOutNodes, roleInNodes := roleInNodes },
          witnessNode)

/-! ### 6. Zero-Tableau Complete Classifier for Pure Horn-$\mathcal{SHIQ}$ (`classifyHornCB`) -/

/-- Subsumption pairs: every pair for an unsatisfiable class, the known subsumers otherwise. -/
def cbSubsArr (namedClasses : List IRI) (unsatFull : Std.HashSet IRI)
    (knownSups : Std.HashMap IRI (Std.HashSet IRI)) : Array (IRI × IRI) :=
  namedClasses.foldl (fun arr a =>
    if unsatFull.contains a then namedClasses.foldl (fun arr b => arr.push (a, b)) arr
    else (knownSups.getD a {}).fold (fun arr b => arr.push (a, b)) arr) #[]

/-- Build `ClassHierarchy` from exact `knownSups` + `unsatSet` -/
def buildCBHierarchy (namedClasses : List IRI)
    (knownSups : Std.HashMap IRI (Std.HashSet IRI)) (unsatSet : Std.HashSet IRI) : ClassHierarchy :=
  let unsat := namedClasses.filter fun c => c == nothing || unsatSet.contains c
  let unsatFull : Std.HashSet IRI := unsat.foldl (fun s c => s.insert c) {}
  { consistent := true
    classes := namedClasses
    unsatisfiable := unsat
    subsumptions := (cbSubsArr namedClasses unsatFull knownSups).toList }

/-- The told start of a class's subsumers: itself, and `owl:Thing` when it is an output class. -/
def cbInitSups (hasThing : Bool) (a : IRI) : Std.HashSet IRI :=
  let s : Std.HashSet IRI := ({} : Std.HashSet IRI).insert a
  if hasThing then s.insert thing else s

/-- Record one certified subsumption between output classes. -/
def cbAddSub (namedClassSet : Std.HashSet IRI) (ks : Std.HashMap IRI (Std.HashSet IRI))
    (ab : IRI × IRI) : Std.HashMap IRI (Std.HashSet IRI) :=
  if namedClassSet.contains ab.1 && namedClassSet.contains ab.2 then
    ks.alter ab.1 (fun o => some ((o.getD {}).insert ab.2))
  else ks

/-- Known subsumers of the output classes: the told start plus the certified subsumptions. -/
def cbKnownSups (namedClasses : List IRI) (namedClassSet : Std.HashSet IRI) (hasThing : Bool)
    (cbSubs : List (IRI × IRI)) : Std.HashMap IRI (Std.HashSet IRI) :=
  cbSubs.foldl (cbAddSub namedClassSet)
    (namedClasses.foldl (fun ks a => ks.insert a (cbInitSups hasThing a)) {})

/-- Output classes the saturation found unsatisfiable, plus `owl:Nothing` if it is one. -/
def cbUnsatSet (namedClassSet : Std.HashSet IRI) (cbUnsats : List IRI) : Std.HashSet IRI :=
  cbUnsats.foldl (fun s u => if namedClassSet.contains u then s.insert u else s)
    (if namedClassSet.contains nothing then ({} : Std.HashSet IRI).insert nothing else {})

/-- Class `a` is covered: unsatisfiable, or it has a witness node whose output classes are all
    known subsumers (node 0 for `owl:Thing`). -/
def cbCovers (m : CBCanonicalModel) (witnessNode : Std.HashMap IRI Nat)
    (namedClassSet unsatSet : Std.HashSet IRI) (knownSups : Std.HashMap IRI (Std.HashSet IRI))
    (a : IRI) : Bool :=
  if a == nothing || unsatSet.contains a then true
  else if a == thing then
    -- `owl:Thing` is witnessed by node 0 iff every named class true at node 0 is in `knownSups[thing]`
    let ksA := knownSups.getD a {}
    m.numNodes > 0 &&
    (m.nodeClasses.getD 0 {}).toList.all fun b =>
      !namedClassSet.contains b || ksA.contains b
  else
    match witnessNode[a]? with
    | none => false
    | some x =>
      let ksA := knownSups.getD a {}
      x < m.numNodes &&
      m.hasCls a x &&
      (m.nodeClasses.getD x {}).toList.all fun b =>
        !namedClassSet.contains b || ksA.contains b

/-- Class `a` is covered on an `UnravelGraph`: unsatisfiable, or it has a witness node whose
    output classes are all known subsumers (node 0 for `owl:Thing`). -/
def cbCoversUnravel (g : UnravelGraph) (witnessNode : Std.HashMap IRI Nat)
    (namedClassSet unsatSet : Std.HashSet IRI) (knownSups : Std.HashMap IRI (Std.HashSet IRI))
    (a : IRI) : Bool :=
  if a == nothing || unsatSet.contains a then true
  else if a == thing then
    let ksA := knownSups.getD a {}
    g.numNodes > 0 &&
    (g.nodeClasses.getD 0 {}).toList.all fun b =>
      !namedClassSet.contains b || ksA.contains b
  else
    match witnessNode[a]? with
    | none => false
    | some x =>
      let ksA := knownSups.getD a {}
      x < g.numNodes &&
      g.hasCls a x &&
      (g.nodeClasses.getD x {}).toList.all fun b =>
        !namedClassSet.contains b || ksA.contains b

/-- Zero-tableau kernel-verified complete classifier for pure Horn-$\mathcal{SHIQ}$ TBoxes.
    Returns `some h` iff:
    1. `o` is pure Horn-$\mathcal{SHIQ}$ (`norm.isPureHornSHIQ`),
    2. `checkCBSound norm cert w = true` (every derived subsumption/unsat is entailed),
    3. either the infinite tree-unravelled canonical model (`checkUnravelModel o g w = true`)
       or the finite canonical model (`checkCBCanonicalModel o m w = true`) is verified, and
    4. every live named class `a` has a witness node `x_a` with `hasCls a x_a = true`
       and every class `b` true at `x_a` is already certified entailed from `a`.
    Returns `none` immediately on non-Horn ontologies or whenever any check does not close,
    falling back seamlessly to KP enhanced traversal. -/
def classifyHornCB (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8)
    (maxContexts : Nat := 16384) (maxCtxSize : Nat := 128) (maxLinks : Nat := 131072) :
    Option ClassHierarchy :=
  if !isPureHornSHIQFast o then none
  else
  let norm := extractHornSHIQ o
  if !norm.isPureHornSHIQ then none
  else
    let effMaxContexts := max maxContexts (norm.table.classes.size * 4)
    let effMaxLinks := max maxLinks (norm.table.classes.size * 32)
    let cert := saturateHornSHI norm effMaxContexts maxCtxSize effMaxLinks
    if !checkCBSound norm cert numWorkers then none
    else
      let cbUnsats := extractNamedUnsats norm cert
      if cbUnsats.contains thing then
        some {
          consistent := false
          classes := namedClasses
          unsatisfiable := namedClasses
          subsumptions := []
          equivalences := []
          directParents := []
        }
      else
      let namedClassSet : Std.HashSet IRI := namedClasses.foldl (fun s c => s.insert c) {}
      let knownSups := cbKnownSups namedClasses namedClassSet (namedClassSet.contains thing)
        (extractNamedSubs norm cert)
      let unsatSet := cbUnsatSet namedClassSet cbUnsats
      let clsArr := namedClasses.toArray
      -- Fast path: infinite unravelled canonical model (handles functional/inverse cycles &
      -- transitive roles with zero node copying and zero transitive edge materialization).
      let gw := buildUnravelGraph o norm cert
      if checkUnravelModel o gw.1 numWorkers then
        let covered := allRangePar clsArr.size (fun idx =>
          match clsArr[idx]? with
          | none => false
          | some a => cbCoversUnravel gw.1 gw.2 namedClassSet unsatSet knownSups a) numWorkers
        if covered then some (buildCBHierarchy namedClasses knownSups unsatSet)
        else none
      else
        -- Fallback: finite `CBCanonicalModel` (handles length-≥2 general role chains).
        let mw := buildCBCanonicalModel o norm cert
        if !checkCBCanonicalModel o mw.1 numWorkers then none
        else
          let covered := allRangePar clsArr.size (fun idx =>
            match clsArr[idx]? with
            | none => false
            | some a => cbCovers mw.1 mw.2 namedClassSet unsatSet knownSups a) numWorkers
          if covered then
            some (buildCBHierarchy namedClasses knownSups unsatSet)
          else none

/-- Worker-count invariance for `checkAdjConsistent`, `checkCBCanonicalModel`, and `classifyHornCB`. -/
theorem checkAdjConsistent_workers_eq (m : CBCanonicalModel) (w : Nat) :
    checkAdjConsistent m w = checkAdjConsistent m 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkAdjConsistent, Bool.and_eq_true, allRangePar_iff]

theorem checkCBCanonicalModel_workers_eq (o : Ontology) (m : CBCanonicalModel) (w : Nat) :
    checkCBCanonicalModel o m w = checkCBCanonicalModel o m 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkCBCanonicalModel, Bool.and_eq_true, checkAdjConsistent_workers_eq, allRangePar_iff]

theorem classifyHornCB_workers_eq (o : Ontology) (namedClasses : List IRI)
    (w maxContexts maxCtxSize maxLinks : Nat) :
    classifyHornCB o namedClasses w maxContexts maxCtxSize maxLinks =
      classifyHornCB o namedClasses 1 maxContexts maxCtxSize maxLinks := by
  dsimp only [classifyHornCB]
  rw [checkCBSound_workers_eq, checkUnravelModel_workers_eq, checkCBCanonicalModel_workers_eq]
  have hall : ∀ (n : Nat) (f : Nat → Bool), allRangePar n f w = allRangePar n f 1 := fun n f => by
    apply Bool.eq_iff_iff.mpr
    simp only [allRangePar_iff]
  simp only [hall]

/-! ### 7. Soundness and completeness of `classifyHornCB` -/

private theorem cb_mem_foldl_insert (L : List IRI) (s0 : Std.HashSet IRI) (x : IRI) :
    x ∈ L.foldl (fun s c => s.insert c) s0 ↔ x ∈ s0 ∨ x ∈ L := by
  induction L generalizing s0 with
  | nil => simp
  | cons c rest ih =>
    rw [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((rfl | h) | h)
      · exact .inr (.inl rfl)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | rfl | h)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr h

private theorem cb_mem_foldl_push (a : IRI) (L : List IRI) (arr : Array (IRI × IRI)) (x : IRI × IRI) :
    x ∈ (L.foldl (fun arr b => arr.push (a, b)) arr).toList ↔ x ∈ arr.toList ∨ ∃ b ∈ L, x = (a, b) := by
  induction L generalizing arr with
  | nil => simp
  | cons b rest ih =>
    rw [List.foldl_cons, ih, Array.toList_push, List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h | h) | ⟨c, hc, rfl⟩)
      · exact .inl h
      · exact .inr ⟨b, List.mem_cons_self .., h⟩
      · exact .inr ⟨c, List.mem_cons_of_mem _ hc, rfl⟩
    · rintro (h | ⟨c, hc, rfl⟩)
      · exact .inl (.inl h)
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact .inl (.inr rfl)
        · exact .inr ⟨c, hc, rfl⟩

theorem mem_cbSubsArr {NC : List IRI} {uf : Std.HashSet IRI}
    {ks : Std.HashMap IRI (Std.HashSet IRI)} {a b : IRI} :
    (a, b) ∈ (cbSubsArr NC uf ks).toList ↔
      a ∈ NC ∧ (if uf.contains a then b ∈ NC else b ∈ ks.getD a {}) := by
  unfold cbSubsArr
  have key : ∀ (L : List IRI) (arr : Array (IRI × IRI)),
      (a, b) ∈ (L.foldl (fun arr a =>
        if uf.contains a then NC.foldl (fun arr b => arr.push (a, b)) arr
        else (ks.getD a {}).fold (fun arr b => arr.push (a, b)) arr) arr).toList ↔
      (a, b) ∈ arr.toList ∨ (a ∈ L ∧ (if uf.contains a then b ∈ NC else b ∈ ks.getD a {})) := by
    intro L
    induction L with
    | nil => intro arr; simp
    | cons c rest ih =>
      intro arr
      rw [List.foldl_cons, ih]
      have hstep : (a, b) ∈ (if uf.contains c then NC.foldl (fun arr b => arr.push (c, b)) arr
          else (ks.getD c {}).fold (fun arr b => arr.push (c, b)) arr).toList ↔
          (a, b) ∈ arr.toList ∨ (a = c ∧ (if uf.contains c then b ∈ NC else b ∈ ks.getD c {})) := by
        split
        · rw [cb_mem_foldl_push]
          constructor
          · rintro (h | ⟨d, hd, he⟩)
            · exact .inl h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact .inr ⟨rfl, hd⟩
          · rintro (h | ⟨rfl, hd⟩)
            · exact .inl h
            · exact .inr ⟨b, hd, rfl⟩
        · rw [Std.HashSet.fold_eq_foldl_toList, cb_mem_foldl_push]
          constructor
          · rintro (h | ⟨d, hd, he⟩)
            · exact .inl h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact .inr ⟨rfl, Std.HashSet.mem_toList.mp hd⟩
          · rintro (h | ⟨rfl, hd⟩)
            · exact .inl h
            · exact .inr ⟨b, Std.HashSet.mem_toList.mpr hd, rfl⟩
      rw [hstep, List.mem_cons]
      constructor
      · rintro ((h | ⟨rfl, h⟩) | ⟨hr, h⟩)
        · exact .inl h
        · exact .inr ⟨.inl rfl, h⟩
        · exact .inr ⟨.inr hr, h⟩
      · rintro (h | ⟨rfl | hr, h⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr ⟨rfl, h⟩)
        · exact .inr ⟨hr, h⟩
  rw [key]; simp

/-- Every known subsumer is an output class and is entailed. -/
private theorem cbKnownSups_sound {dm : DatatypeMap} {o : Ontology} {NC : List IRI}
    {nset : Std.HashSet IRI} (hnset : ∀ x, x ∈ nset ↔ x ∈ NC)
    {subs : List (IRI × IRI)} (hsubs : ∀ a b, (a, b) ∈ subs → Entails dm o [.subClassOf (.named a) (.named b)])
    {x y : IRI} (hy : y ∈ (cbKnownSups NC nset (nset.contains thing) subs).getD x {}) :
    y ∈ NC ∧ Entails dm o [.subClassOf (.named x) (.named y)] := by
  have hrefl : ∀ a, Entails dm o [.subClassOf (.named a) (.named a)] := by
    rintro a i ⟨assign, hs⟩
    exact ⟨assign, fun q hq => by rw [List.mem_singleton.mp hq]; exact fun _ h => h⟩
  have hthing : ∀ a, Entails dm o [.subClassOf (.named a) (.named thing)] := by
    rintro a i ⟨assign, hs⟩
    exact ⟨assign, fun q hq => by rw [List.mem_singleton.mp hq]; exact fun z _ => (i.withAnonymous assign).thingExt z⟩
  let P (ks : Std.HashMap IRI (Std.HashSet IRI)) : Prop :=
    ∀ x y, y ∈ ks.getD x {} → y ∈ NC ∧ Entails dm o [.subClassOf (.named x) (.named y)]
  have hinit : ∀ (L : List IRI) (ks : Std.HashMap IRI (Std.HashSet IRI)), (∀ c ∈ L, c ∈ NC) → P ks →
      P (L.foldl (fun ks a => ks.insert a (cbInitSups (nset.contains thing) a)) ks) := by
    intro L
    induction L with
    | nil => intro ks _ h; exact h
    | cons c rest ih =>
      intro ks hL h
      apply ih _ (fun d hd => hL d (List.mem_cons_of_mem _ hd))
      intro x y hy
      rw [Std.HashMap.getD_insert] at hy
      split at hy
      · rename_i hcx
        have hcx' : c = x := beq_iff_eq.mp hcx
        subst hcx'
        unfold cbInitSups at hy
        dsimp only at hy
        have hc : c ∈ NC := hL c (List.mem_cons_self ..)
        split at hy
        · rename_i hT
          rcases Std.HashSet.mem_insert.mp hy with h1 | h1
          · have : thing = y := beq_iff_eq.mp h1
            subst this
            exact ⟨(hnset _).mp (Std.HashSet.contains_iff_mem.mp hT), hthing c⟩
          · rcases Std.HashSet.mem_insert.mp h1 with h2 | h2
            · have : c = y := beq_iff_eq.mp h2
              subst this; exact ⟨hc, hrefl c⟩
            · simp at h2
        · rcases Std.HashSet.mem_insert.mp hy with h2 | h2
          · have : c = y := beq_iff_eq.mp h2
            subst this; exact ⟨hc, hrefl c⟩
          · simp at h2
      · exact h x y hy
  have hadd : ∀ (L : List (IRI × IRI)) (ks : Std.HashMap IRI (Std.HashSet IRI)), (∀ ab ∈ L, ab ∈ subs) →
      P ks → P (L.foldl (cbAddSub nset) ks) := by
    intro L
    induction L with
    | nil => intro ks _ h; exact h
    | cons ab rest ih =>
      intro ks hL h
      apply ih _ (fun d hd => hL d (List.mem_cons_of_mem _ hd))
      unfold cbAddSub
      split
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        intro x y hy
        rw [Std.HashMap.getD_alter] at hy
        split at hy
        · rename_i hax
          have hax' : ab.1 = x := beq_iff_eq.mp hax
          subst hax'
          simp only [Option.getD_some] at hy
          rcases Std.HashSet.mem_insert.mp hy with h1 | h1
          · have : ab.2 = y := beq_iff_eq.mp h1
            subst this
            exact ⟨(hnset _).mp (Std.HashSet.contains_iff_mem.mp hc.2),
              hsubs ab.1 ab.2 (hL ab (List.mem_cons_self ..))⟩
          · exact h ab.1 y (by rw [Std.HashMap.getD_eq_getD_getElem?]; exact h1)
        · exact h x y hy
      · exact h
  have hP := hadd subs _ (fun _ h => h)
    (hinit NC {} (fun _ h => h) (fun x y hy => by simp at hy))
  exact hP x y hy

/-- `owl:Thing`, when it is an output class, is a known subsumer of every output class. -/
private theorem thing_mem_cbKnownSups {NC : List IRI} {nset : Std.HashSet IRI}
    {subs : List (IRI × IRI)} (hT : nset.contains thing = true) {a : IRI} (ha : a ∈ NC) :
    thing ∈ (cbKnownSups NC nset (nset.contains thing) subs).getD a {} := by
  let Q (ks : Std.HashMap IRI (Std.HashSet IRI)) (S : IRI → Prop) : Prop :=
    ∀ x, S x → thing ∈ ks.getD x {}
  have hinit : ∀ (L : List IRI) (ks : Std.HashMap IRI (Std.HashSet IRI)) (S : IRI → Prop), Q ks S →
      Q (L.foldl (fun ks a => ks.insert a (cbInitSups (nset.contains thing) a)) ks)
        (fun x => S x ∨ x ∈ L) := by
    intro L
    induction L with
    | nil => intro ks S h x hx; simp at hx; exact h x hx
    | cons c rest ih =>
      intro ks S h
      have h' := ih (ks.insert c (cbInitSups (nset.contains thing) c)) (fun x => S x ∨ x = c) (by
        intro x hx
        rw [Std.HashMap.getD_insert]
        split
        · unfold cbInitSups; simp [hT]
        · rename_i hcx
          rcases hx with hx | rfl
          · exact h x hx
          · simp at hcx)
      intro x hx
      apply h' x
      rcases hx with hx | hx
      · exact .inl (.inl hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl (.inr rfl)
        · exact .inr hx
  have hadd : ∀ (L : List (IRI × IRI)) (ks : Std.HashMap IRI (Std.HashSet IRI)) (x : IRI),
      thing ∈ ks.getD x {} → thing ∈ (L.foldl (cbAddSub nset) ks).getD x {} := by
    intro L
    induction L with
    | nil => intro ks x h; exact h
    | cons ab rest ih =>
      intro ks x h
      apply ih
      unfold cbAddSub
      split
      · rw [Std.HashMap.getD_alter]
        split
        · rename_i hax
          have hax' : ab.1 = x := beq_iff_eq.mp hax
          subst hax'
          simp only [Option.getD_some]
          exact Std.HashSet.mem_insert.mpr (.inr (by rw [← Std.HashMap.getD_eq_getD_getElem?]; exact h))
        · exact h
      · exact h
  exact hadd subs _ a (hinit NC {} (fun _ => False) (fun x hx => hx.elim) a (.inr ha))

private theorem mem_cbUnsatSet {nset : Std.HashSet IRI} {us : List IRI} {u : IRI}
    (h : u ∈ cbUnsatSet nset us) : u ∈ nset ∧ (u = nothing ∨ u ∈ us) := by
  unfold cbUnsatSet at h
  have key : ∀ (L : List IRI) (s : Std.HashSet IRI), u ∈ L.foldl
      (fun s u => if nset.contains u then s.insert u else s) s → u ∈ s ∨ (u ∈ nset ∧ u ∈ L) := by
    intro L
    induction L with
    | nil => intro s h; exact .inl h
    | cons c rest ih =>
      intro s h
      rcases ih _ h with h | ⟨hn, hr⟩
      · dsimp only at h
        split at h
        · rename_i hc
          rcases Std.HashSet.mem_insert.mp h with h | h
          · have : c = u := beq_iff_eq.mp h
            subst this
            exact .inr ⟨Std.HashSet.contains_iff_mem.mp hc, List.mem_cons_self ..⟩
          · exact .inl h
        · exact .inl h
      · exact .inr ⟨hn, List.mem_cons_of_mem _ hr⟩
  rcases key us _ h with h | ⟨hn, hr⟩
  · split at h
    · rename_i hc
      rcases Std.HashSet.mem_insert.mp h with h | h
      · have : nothing = u := beq_iff_eq.mp h
        subst this
        exact ⟨Std.HashSet.contains_iff_mem.mp hc, .inl rfl⟩
      · simp at h
    · simp at h
  · exact ⟨hn, .inr hr⟩

/-- What a covered class gives: it is flagged unsatisfiable, or a node of the model holds it and
    every output class at that node is a known subsumer. -/
private theorem cbCovers_spec {m : CBCanonicalModel} {wn : Std.HashMap IRI Nat}
    {nset us : Std.HashSet IRI} {ks : Std.HashMap IRI (Std.HashSet IRI)} {a : IRI}
    (h : cbCovers m wn nset us ks a = true) :
    (a = nothing ∨ us.contains a = true) ∨
    ∃ x, x < m.numNodes ∧ m.hasCls a x = true ∧
      ∀ b, (m.nodeClasses.getD x {}).contains b = true → nset.contains b = true →
        (ks.getD a {}).contains b = true := by
  unfold cbCovers at h
  split at h
  · rename_i hc
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    exact .inl hc
  · split at h
    · rename_i _ hT
      have hT' : a = thing := beq_iff_eq.mp hT
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨hn, hall⟩ := h
      refine .inr ⟨0, hn, by subst hT'; simp [CBCanonicalModel.hasCls], fun b hb hbn => ?_⟩
      rcases hall b (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hb)) with h | h
      · rw [hbn] at h; cases h
      · exact h
    · split at h
      · cases h
      · rename_i x _
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true'] at h
        obtain ⟨⟨hx, ha⟩, hall⟩ := h
        refine .inr ⟨x, hx, ha, fun b hb hbn => ?_⟩
        rcases hall b (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hb)) with h | h
        · rw [hbn] at h; cases h
        · exact h

private theorem cbCoversUnravel_spec {g : UnravelGraph} {wn : Std.HashMap IRI Nat}
    {nset us : Std.HashSet IRI} {ks : Std.HashMap IRI (Std.HashSet IRI)} {a : IRI}
    (h : cbCoversUnravel g wn nset us ks a = true) :
    (a = nothing ∨ us.contains a = true) ∨
    ∃ x, x < g.numNodes ∧ g.hasCls a x = true ∧
      ∀ b, (g.nodeClasses.getD x {}).contains b = true → nset.contains b = true →
        (ks.getD a {}).contains b = true := by
  unfold cbCoversUnravel at h
  split at h
  · rename_i hc
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    exact .inl hc
  · split at h
    · rename_i _ hT
      have hT' : a = thing := beq_iff_eq.mp hT
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨hn, hall⟩ := h
      refine .inr ⟨0, hn, by subst hT'; simp [UnravelGraph.hasCls], fun b hb hbn => ?_⟩
      rcases hall b (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hb)) with h | h
      · rw [hbn] at h; cases h
      · exact h
    · split at h
      · cases h
      · rename_i x _
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true'] at h
        obtain ⟨⟨hx, ha⟩, hall⟩ := h
        refine .inr ⟨x, hx, ha, fun b hb hbn => ?_⟩
        rcases hall b (Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hb)) with h | h
        · rw [hbn] at h; cases h
        · exact h

/-- Shared completeness assembly from any certified witness model (`CBCanonicalModel` or `UnravelGraph`). -/
private theorem cbHierarchy_sound_complete_of_model {dm : DatatypeMap} {o : Ontology} {NC : List IRI}
    {nset us : Std.HashSet IRI} {ks : Std.HashMap IRI (Std.HashSet IRI)}
    {numNodes : Nat} {nodeClasses : Array (Std.HashSet IRI)}
    (hsatO : Satisfiable dm o)
    (hnset : ∀ x, x ∈ nset ↔ x ∈ NC)
    (hKs : ∀ x y, y ∈ ks.getD x {} → y ∈ NC ∧ Entails dm o [.subClassOf (.named x) (.named y)])
    (hUs : ∀ u ∈ us, Entails dm o [.subClassOf (.named u) (.named nothing)])
    (hThingKs : ∀ a ∈ NC, nset.contains thing = true → thing ∈ ks.getD a {})
    (hM : ∀ a b, Entails dm o [.subClassOf (.named a) (.named b)] → ∀ x, x < numNodes →
      (if a == thing then true else if a == nothing then false else (nodeClasses.getD x {}).contains a) = true →
      (if b == thing then true else if b == nothing then false else (nodeClasses.getD x {}).contains b) = true)
    (hcov : ∀ a ∈ NC, (a = nothing ∨ us.contains a = true) ∨
      ∃ x, x < numNodes ∧
        (if a == thing then true else if a == nothing then false else (nodeClasses.getD x {}).contains a) = true ∧
        ∀ b, (nodeClasses.getD x {}).contains b = true → nset.contains b = true →
          (ks.getD a {}).contains b = true) :
    let h := buildCBHierarchy NC ks us
    (h.consistent = false → ¬ Satisfiable dm o) ∧
    (h.consistent = true →
      Satisfiable dm o ∧
      (∀ c, c ∈ h.unsatisfiable ↔
        c ∈ NC ∧ Entails dm o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ NC ∧ b ∈ NC ∧ Entails dm o [.subClassOf (.named a) (.named b)])) := by
  have hLive : ∀ a ∈ NC, a ≠ nothing → us.contains a = false →
      ¬ Entails dm o [.subClassOf (.named a) (.named nothing)] ∧
      ∀ b ∈ NC, Entails dm o [.subClassOf (.named a) (.named b)] → b ∈ ks.getD a {} := by
    intro a ha haN haU
    rcases hcov a ha with hc | ⟨x, hx, hax, hall⟩
    · rcases hc with hc | hc
      · exact absurd hc haN
      · rw [haU] at hc; cases hc
    refine ⟨fun he => ?_, fun b hb he => ?_⟩
    · have := hM a nothing he x hx hax
      simp [thing, nothing] at this
    · have hbx := hM a b he x hx hax
      by_cases hbT : b = thing
      · subst hbT
        exact hThingKs a ha (Std.HashSet.contains_iff_mem.mpr ((hnset _).mpr hb))
      · by_cases hbN : b = nothing
        · subst hbN; simp [thing, nothing] at hbx
        · have hbx' : (nodeClasses.getD x {}).contains b = true := by
            simpa [hbT, hbN] using hbx
          exact Std.HashSet.contains_iff_mem.mp
            (hall b hbx' (Std.HashSet.contains_iff_mem.mpr ((hnset _).mpr hb)))
  have hunsIff : ∀ c ∈ NC, ((c == nothing || us.contains c) = true ↔
      Entails dm o [.subClassOf (.named c) (.named nothing)]) := by
    intro c hc
    constructor
    · intro h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · have : c = nothing := beq_iff_eq.mp h
        subst this
        rintro i ⟨assign, hs⟩
        exact ⟨assign, fun q hq => by rw [List.mem_singleton.mp hq]; exact fun _ h => h⟩
      · exact hUs c (Std.HashSet.contains_iff_mem.mp h)
    · intro he
      by_cases hN : c = nothing
      · simp [hN]
      · cases hU : us.contains c with
        | true => simp
        | false => exact absurd he (hLive c hc hN hU).1
  have hent_of_unsat : ∀ a b, Entails dm o [.subClassOf (.named a) (.named nothing)] →
      Entails dm o [.subClassOf (.named a) (.named b)] := by
    rintro a b he i hm
    obtain ⟨assign, hq⟩ := he i hm
    refine ⟨assign, fun q hq' => ?_⟩
    rw [List.mem_singleton.mp hq']
    intro x hx
    exact absurd (hq _ (List.mem_singleton_self _) x hx) ((i.withAnonymous assign).nothingExt x)
  refine ⟨fun hc => Bool.noConfusion hc, fun _ => ⟨hsatO, fun c => ?_, fun a b => ?_⟩⟩
  · simp only [buildCBHierarchy, List.mem_filter]
    constructor
    · rintro ⟨hc, hu⟩; exact ⟨hc, (hunsIff c hc).mp hu⟩
    · rintro ⟨hc, he⟩; exact ⟨hc, (hunsIff c hc).mpr he⟩
  · simp only [buildCBHierarchy]
    rw [mem_cbSubsArr]
    have huf : ∀ a, (List.foldl (fun s c => s.insert c) ({} : Std.HashSet IRI)
        (List.filter (fun c => c == nothing || us.contains c) NC)).contains a = true ↔
        a ∈ NC ∧ (a == nothing || us.contains a) = true := by
      intro a
      rw [Std.HashSet.contains_iff_mem, cb_mem_foldl_insert, List.mem_filter]
      simp
    constructor
    · rintro ⟨ha, hb⟩
      split at hb
      · rename_i hu
        obtain ⟨-, hu⟩ := (huf a).mp hu
        exact ⟨ha, hb, hent_of_unsat a b ((hunsIff a ha).mp hu)⟩
      · obtain ⟨hbM, he⟩ := hKs a b hb
        exact ⟨ha, hbM, he⟩
    · rintro ⟨ha, hb, he⟩
      refine ⟨ha, ?_⟩
      split
      · exact hb
      · rename_i hu
        have hu' : ¬ (a ∈ NC ∧ (a == nothing || us.contains a) = true) := fun h => hu ((huf a).mpr h)
        simp only [Bool.or_eq_true, beq_iff_eq, not_and, not_or] at hu'
        obtain ⟨haN, haU⟩ := hu' ha
        exact (hLive a ha haN (by simpa using haU)).2 b hb he

/-- `classifyHornCB` is sound and complete for every datatype map. -/
theorem classifyHornCB_sound_complete {dm : DatatypeMap} {o : Ontology} {NC : List IRI}
    {numWorkers maxContexts maxCtxSize maxLinks : Nat} {h : ClassHierarchy}
    (hcls : classifyHornCB o NC numWorkers maxContexts maxCtxSize maxLinks = some h) :
    (h.consistent = false → ¬ Satisfiable dm o) ∧
    (h.consistent = true →
      Satisfiable dm o ∧
      (∀ c, c ∈ h.unsatisfiable ↔
        c ∈ NC ∧ Entails dm o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ NC ∧ b ∈ NC ∧ Entails dm o [.subClassOf (.named a) (.named b)])) := by
  unfold classifyHornCB at hcls
  dsimp only at hcls
  split at hcls
  · cases hcls
  split at hcls
  · cases hcls
  rename_i hpure
  split at hcls
  · cases hcls
  rename_i hchk
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hchk
  generalize hcertDef : saturateHornSHI (extractHornSHIQ o)
    (max maxContexts ((extractHornSHIQ o).table.classes.size * 4)) maxCtxSize
    (max maxLinks ((extractHornSHIQ o).table.classes.size * 32)) = cert at hcls hchk
  have hUns : ∀ u ∈ extractNamedUnsats (extractHornSHIQ o) cert,
      Entails dm o [.subClassOf (.named u) (.named nothing)] :=
    fun u hu => extractNamedUnsats_sound hchk hu
  have hSubs : ∀ a b, (a, b) ∈ extractNamedSubs (extractHornSHIQ o) cert →
      Entails dm o [.subClassOf (.named a) (.named b)] :=
    fun a b hab => extractNamedSubs_sound hchk hab
  split at hcls
  · -- `owl:Thing` is unsatisfiable: inconsistent.
    rename_i hT
    simp only [Option.some.injEq] at hcls
    subst hcls
    refine ⟨fun _ => ?_, fun hc => by cases hc⟩
    rintro ⟨i, hm⟩
    obtain ⟨assign, hq⟩ := hUns thing (List.contains_iff_mem.mp hT) i hm
    let x : i.Object := Classical.choice i.objectNonempty
    exact (i.withAnonymous assign).nothingExt x
      (hq _ (List.mem_singleton_self _) x ((i.withAnonymous assign).thingExt x))
  have hnset : ∀ x, x ∈ NC.foldl (fun s c => s.insert c) ({} : Std.HashSet IRI) ↔ x ∈ NC := by
    intro x; rw [cb_mem_foldl_insert]; simp
  generalize hnsDef : NC.foldl (fun s c => s.insert c) ({} : Std.HashSet IRI) = nset at hcls hnset
  generalize hksDef : cbKnownSups NC nset (nset.contains thing)
    (extractNamedSubs (extractHornSHIQ o) cert) = ks at hcls
  generalize husDef : cbUnsatSet nset (extractNamedUnsats (extractHornSHIQ o) cert) = us at hcls
  have hKs : ∀ x y, y ∈ ks.getD x {} → y ∈ NC ∧ Entails dm o [.subClassOf (.named x) (.named y)] := by
    intro x y hy; rw [← hksDef] at hy; exact cbKnownSups_sound hnset hSubs hy
  have hUs : ∀ u ∈ us, Entails dm o [.subClassOf (.named u) (.named nothing)] := by
    intro u hu
    rw [← husDef] at hu
    rcases (mem_cbUnsatSet hu).2 with rfl | hu
    · rintro i ⟨assign, hs⟩
      exact ⟨assign, fun q hq => by rw [List.mem_singleton.mp hq]; exact fun _ h => h⟩
    · exact hUns u hu
  have hThingKs : ∀ a ∈ NC, nset.contains thing = true → thing ∈ ks.getD a {} := by
    intro a ha hT; rw [← hksDef]; exact thing_mem_cbKnownSups hT ha
  split at hcls
  · -- Fast path: infinite unravelled canonical model
    rename_i hunr
    split at hcls
    rotate_left
    · cases hcls
    rename_i hcov
    simp only [Option.some.injEq] at hcls
    subst hcls
    generalize hgw : buildUnravelGraph o (extractHornSHIQ o) cert = gw at hunr hcov
    obtain ⟨hne, hsat⟩ := checkUnravelModel_sound (dm := dm) hunr
    have hcov' := (allRangePar_iff _ _ numWorkers).mp hcov
    refine cbHierarchy_sound_complete_of_model (numNodes := gw.1.numNodes) (nodeClasses := gw.1.nodeClasses)
      ⟨_, satisfies_models hsat⟩ hnset hKs hUs hThingKs ?_ ?_
    · intro a b he x hx ha
      obtain ⟨assign, hq⟩ := he _ (satisfies_models hsat)
      exact hq _ (List.mem_singleton_self _) (UnravelNode.mkRoot ⟨x, hx⟩) ha
    · intro a ha
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
      have h1 := hcov' idx (by simpa using hidx)
      have h2 : cbCoversUnravel gw.1 gw.2 nset us ks NC[idx] = true := by
        simpa [List.getElem?_toArray, hidx] using h1
      exact cbCoversUnravel_spec h2
  · -- Fallback: finite `CBCanonicalModel`
    split at hcls
    · cases hcls
    rename_i hmod
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hmod
    split at hcls
    rotate_left
    · cases hcls
    rename_i hcov
    simp only [Option.some.injEq] at hcls
    subst hcls
    generalize hmw : buildCBCanonicalModel o (extractHornSHIQ o) cert = mw at hmod hcov
    obtain ⟨hne, hsat⟩ := checkCBCanonicalModel_sound (dm := dm) hmod
    have hcov' := (allRangePar_iff _ _ numWorkers).mp hcov
    refine cbHierarchy_sound_complete_of_model (numNodes := mw.1.numNodes) (nodeClasses := mw.1.nodeClasses)
      ⟨_, satisfies_models hsat⟩ hnset hKs hUs hThingKs ?_ ?_
    · intro a b he x hx ha
      obtain ⟨assign, hq⟩ := he _ (satisfies_models hsat)
      exact hq _ (List.mem_singleton_self _) ⟨x, hx⟩ ha
    · intro a ha
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
      have h1 := hcov' idx (by simpa using hidx)
      have h2 : cbCovers mw.1 mw.2 nset us ks NC[idx] = true := by
        simpa [List.getElem?_toArray, hidx] using h1
      exact cbCovers_spec h2

end Sabrina.OWL2.HornCB
