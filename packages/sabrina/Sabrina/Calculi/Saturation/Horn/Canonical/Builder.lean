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

end Sabrina.OWL2.HornCB
