import Sabrina.Calculi.Saturation.Horn.Canonical.Checker

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

/-! ### 5. Fast Canonical Model Builder (`buildCBCanonicalModel`) -/

def dedupSortNat (xs : Array Nat) : Array Nat := Id.run do
  if xs.size ≤ 1 then return xs
  let sorted := xs.qsort (· < ·)
  let mut out : Array Nat := Array.mkEmpty sorted.size
  let mut prev : Nat := sorted[0]!
  out := out.push prev
  for i in [1:sorted.size] do
    let v := sorted[i]!
    if v != prev then
      out := out.push v
      prev := v
  return out

/-- Build a model from node classes and edges `(role, source, target)`, with the sorted,
    deduplicated adjacency and the indexes `checkAdjConsistent` expects. -/
def mkCBModel (nc : Array (Std.HashSet IRI)) (edges : Array (IRI × Nat × Nat)) : CBCanonicalModel := Id.run do
  let n := nc.size
  let mut oa : Array (Std.HashMap IRI (Array Nat)) := Array.replicate n {}
  let mut ia : Array (Std.HashMap IRI (Array Nat)) := Array.replicate n {}
  for (r, u, v) in edges do
    if u < n && v < n then
      oa := oa.modify u fun mp => mp.alter r (fun o => some ((o.getD #[]).push v))
      ia := ia.modify v fun mp => mp.alter r (fun o => some ((o.getD #[]).push u))
  let mut clsNodes : Std.HashMap IRI (Array Nat) := {}
  let mut roleOut : Std.HashMap IRI (Array Nat) := {}
  let mut roleIn : Std.HashMap IRI (Array Nat) := {}
  for u in [0:n] do
    for c in nc[u]! do
      clsNodes := clsNodes.alter c (fun o => some ((o.getD #[]).push u))
    let mut om : Std.HashMap IRI (Array Nat) := {}
    for (r, ys) in (oa[u]!).toList do
      let ds := dedupSortNat ys
      if !ds.isEmpty then
        om := om.insert r ds
        roleOut := roleOut.alter r (fun o => some ((o.getD #[]).push u))
    oa := oa.set! u om
    let mut im : Std.HashMap IRI (Array Nat) := {}
    for (r, ys) in (ia[u]!).toList do
      let ds := dedupSortNat ys
      if !ds.isEmpty then
        im := im.insert r ds
        roleIn := roleIn.alter r (fun o => some ((o.getD #[]).push u))
    ia := ia.set! u im
  return { numNodes := n, nodeClasses := nc, outAdj := oa, inAdj := ia,
           clsNodes := clsNodes, roleOutNodes := roleOut, roleInNodes := roleIn }

/-- Insert `v` into a strictly ascending array, keeping it strictly ascending. -/
def insertSortedNat (xs : Array Nat) (v : Nat) : Array Nat := Id.run do
  let mut lo := 0
  let mut hi := xs.size
  for _ in [0:64] do
    if lo < hi then
      let mid := (lo + hi) / 2
      if xs[mid]! < v then lo := mid + 1 else hi := mid
  if lo < xs.size && xs[lo]! == v then return xs
  return (xs.extract 0 lo).push v ++ xs.extract lo xs.size

/-- Extend `base` by the node classes `nc` (whose first `base.numNodes` entries are `base`'s,
    plus any changes at nodes in `recheck`) and the edges `edges[start:]`, rebuilding only the
    entries those edges and classes touch. Untouched entries stay shared with `base`, so
    `checkCBExtension` recognises them as unchanged at pointer speed, and building costs time
    in proportion to the change. Untrusted: the model checker decides. -/
def extendCBModel (base : CBCanonicalModel) (nc : Array (Std.HashSet IRI))
    (edges : Array (IRI × Nat × Nat)) (start : Nat) (recheck : List Nat := []) :
    CBCanonicalModel := Id.run do
  let n := nc.size
  let n0 := base.numNodes
  if n < n0 || base.outAdj.size != n0 || base.inAdj.size != n0 then return mkCBModel nc edges
  let mut oa := base.outAdj
  let mut ia := base.inAdj
  for _ in [n0:n] do
    oa := oa.push {}
    ia := ia.push {}
  let mut roleOut := base.roleOutNodes
  let mut roleIn := base.roleInNodes
  for i in [start:edges.size] do
    let (r, u, v) := edges[i]!
    if u < n && v < n then
      oa := oa.modify u fun mp => mp.alter r (fun o => some (insertSortedNat (o.getD #[]) v))
      ia := ia.modify v fun mp => mp.alter r (fun o => some (insertSortedNat (o.getD #[]) u))
      roleOut := roleOut.alter r (fun o => some (insertSortedNat (o.getD #[]) u))
      roleIn := roleIn.alter r (fun o => some (insertSortedNat (o.getD #[]) v))
  let mut clsNodes := base.clsNodes
  for u in recheck ++ List.range' n0 (n - n0) do
    if u < n then
      let old := if u < n0 then base.nodeClasses.getD u {} else {}
      for c in nc[u]! do
        if !old.contains c then
          clsNodes := clsNodes.alter c (fun o => some (insertSortedNat (o.getD #[]) u))
  return { numNodes := n, nodeClasses := nc, outAdj := oa, inAdj := ia, clsNodes := clsNodes,
           roleOutNodes := roleOut, roleInNodes := roleIn }

/-- All edges of a model as `(role, source, target)`. -/
def CBCanonicalModel.edgeList (m : CBCanonicalModel) : Array (IRI × Nat × Nat) := Id.run do
  let mut out : Array (IRI × Nat × Nat) := #[]
  for u in [0:m.numNodes] do
    for (r, ys) in (m.outAdj.getD u {}).toList do
      for v in ys do out := out.push (r, u, v)
  return out

/-- Map key for the copy of the witness of `y` kept for oriented role `r` (see
    `buildCBCanonicalModel`'s `split`). The separators never occur in an IRI. -/
def roleWitnessKey (y : IRI) (r : IRI × Bool) : IRI :=
  y ++ "\u0000" ++ r.1 ++ (if r.2 then "\u0000-" else "\u0000+")

/-- The witness reused for `∃r.y`: the copy kept for `r` when there is one. -/
def witnessFor (wmap : Std.HashMap IRI Nat) (y : IRI) (r : IRI × Bool) : Option Nat :=
  match wmap[roleWitnessKey y r]? with
  | some w => some w
  | none => wmap[y]?

/-- Oriented roles whose witnesses must not be shared: those whose converse is a sub-role of
    a role used by an existential or at-least restriction in a left-hand side. A shared
    witness reached along such a role `r` gets a back-edge `r⁻` that can fire a definition
    there, and one witness reached along two such roles closes into a cycle. -/
def backSensitiveRoles (o : Ontology) : Std.HashSet (IRI × Bool) := Id.run do
  let ori : ObjectProperty → IRI × Bool := fun
    | .named q => (q, false)
    | .inverse q => (q, true)
  let conv := fun (r : IRI × Bool) => (r.1, !r.2)
  let rec go (acc : Std.HashSet (IRI × Bool)) : ClassExpr → Std.HashSet (IRI × Bool)
    | .objectSome r f | .objectMin _ r f | .objectExact _ r f => go (acc.insert (ori r)) f
    | .intersection a b | .union a b => go (go acc a) b
    | _ => acc
  let mut lhs : Std.HashSet (IRI × Bool) := {}
  let mut subE : Array ((IRI × Bool) × (IRI × Bool)) := #[]
  for ax in o do
    match ax with
    | .subClassOf l _ => lhs := go lhs l
    | .equivalentClasses cs => for c in cs do lhs := go lhs c
    | .subObjectProperty r s => subE := subE.push (ori r, ori s)
    | .equivalentObjectProperties rs =>
      for r in rs do for s in rs do subE := subE.push (ori r, ori s)
    | .inverseObjectProperties r s =>
      subE := subE.push (ori r, conv (ori s)) |>.push (ori s, conv (ori r))
    | .symmetricObjectProperty r => subE := subE.push (ori r, conv (ori r))
    | _ => pure ()
  -- Close both orientations: `r ⊑ s` gives `r⁻ ⊑ s⁻`.
  subE := subE ++ subE.map fun (a, b) => (conv a, conv b)
  let mut down := lhs
  let mut changed := true
  while changed do
    changed := false
    for (a, b) in subE do
      if down.contains b && !down.contains a then
        down := down.insert a
        changed := true
  return down.fold (init := {}) fun acc t => acc.insert (conv t)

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

  -- Group live links by `(h, r)` for single-step roles and keep only maximal target contexts
  let mut linksByHR : Std.HashMap (Nat × Nat) (Array Nat) := {}
  let mut inParentsByKR : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for lf in cert.linkFacts do
    if lf.h < nCtx && lf.k < nCtx then
      if (oldToNew[lf.h]!).isSome && (oldToNew[lf.k]!).isSome then
        match norm.table.roles[lf.r]? with
        | some [op] =>
          let iri := match op with | .named p => p | .inverse p => p
          if iri != topObjectProperty && iri != bottomObjectProperty then
            linksByHR := linksByHR.alter (lf.h, lf.r) (fun o => some ((o.getD #[]).push lf.k))
            inParentsByKR := inParentsByKR.alter (lf.k, lf.r) (fun o => some ((o.getD #[]).push lf.h))
        | _ => pure ()

  -- Identify roles constrained by `Functional` / `InverseFunctional` / `objectMax` / `objectExact`
  -- so the O(|ks|^2) `maximalKs` filter only runs where cardinality requires merging witnesses.
  let mut cardRoles : Std.HashSet IRI := {}
  let rec collectCardExpr (e : ClassExpr) (acc : Std.HashSet IRI) : Std.HashSet IRI :=
    match e with
    | .objectMax _ r c | .objectExact _ r c =>
      collectCardExpr c (acc.insert (Profile.objPropIRI r))
    | .complement c | .objectSome _ c | .objectAll _ c | .objectMin _ _ c =>
      collectCardExpr c acc
    | .intersection a b | .union a b => collectCardExpr b (collectCardExpr a acc)
    | _ => acc
  for ax in o do
    match ax with
    | .functionalObjectProperty r | .inverseFunctionalObjectProperty r =>
      cardRoles := cardRoles.insert (Profile.objPropIRI r)
    | .subClassOf a b => cardRoles := collectCardExpr b (collectCardExpr a cardRoles)
    | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
      for c in cs do cardRoles := collectCardExpr c cardRoles
    | _ => pure ()

  -- Chosen links per source context, and the per-role copies of their targets. A link along
  -- a role in `split` goes to a copy of the target kept for that role, so one shared witness
  -- is never reached along two roles whose converses can fire a definition there (an
  -- inverse pair would otherwise close into a cycle no tree model has).
  let mut chosenByH : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for ((h, r), ks) in linksByHR.toList do
    if (oldToNew[h]!).isSome then
      if let some [op] := norm.table.roles[r]? then
        let opIri := Profile.objPropIRI op
        let chosenKs :=
          if cardRoles.contains opIri && ks.size ≤ 64 then
            let invR := invRole r
            let incomingParents := inParentsByKR.getD (h, invR) #[]
            ks.filter fun k =>
              !(incomingParents.any fun p =>
                cert.contexts[k]!.all fun e => (ctxDerived[p]!).contains e) &&
              !(ks.any fun k' =>
                k' != k &&
                (cert.contexts[k]!.all fun e => (ctxDerived[k']!).contains e) &&
                (!(cert.contexts[k']!.all fun e => (ctxDerived[k]!).contains e) || k < k'))
          else ks
        for k in chosenKs do
          if (oldToNew[k]!).isSome then
            chosenByH := chosenByH.alter h (fun o => some ((o.getD #[]).push (r, k)))
  let splitIdx : Std.HashSet Nat := Id.run do
    let mut out : Std.HashSet Nat := {}
    if split.isEmpty then return out
    for r in [0:norm.table.roles.size] do
      if let some [op] := norm.table.roles[r]? then
        let key := match op with | .named q => (q, false) | .inverse q => (q, true)
        if split.contains key then out := out.insert r
    return out
  let maxNodes := numBase * 4 + 64
  let mut origin : Array Nat := newToOld
  let mut copyOf : Std.HashMap (Nat × Nat) Nat := {}
  let mut linkEdges : Array (Nat × Nat × Nat) := #[]
  let mut qi := 0
  while qi < origin.size do
    let u := qi
    qi := qi + 1
    for (r, k) in chosenByH.getD (origin[u]!) #[] do
      let shared := (oldToNew[k]!).getD 0
      let mut v := shared
      if splitIdx.contains r then
        if let some c := copyOf[(k, r)]? then
          v := c
        else if origin.size < maxNodes then
          v := origin.size
          origin := origin.push k
          copyOf := copyOf.insert (k, r) v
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

/-- Equivalence groups and direct parents of the satisfiable classes, from the known subsumers. -/
def cbGroups (satClasses : List IRI) (unsatFull : Std.HashSet IRI)
    (knownSups : Std.HashMap IRI (Std.HashSet IRI)) : List (List IRI) × List (IRI × List IRI) :=
  Id.run do
    let mut seenEq : Std.HashSet IRI := {}
    let mut eqGroups : Array (List IRI) := #[]
    for c in satClasses do
      if !seenEq.contains c then
        let ksC := knownSups.getD c {}
        let grp := ksC.toList.filter fun d =>
          !unsatFull.contains d && (knownSups.getD d {}).contains c
        let grp' := if grp.contains c then grp else c :: grp
        for d in grp' do
          seenEq := seenEq.insert d
        eqGroups := eqGroups.push grp'
    let mut dpArr : Array (IRI × List IRI) := #[]
    for c in satClasses do
      let ksC := knownSups.getD c {}
      let strictSups := ksC.toList.filter fun p =>
        p != c && !unsatFull.contains p && !(knownSups.getD p {}).contains c
      let direct := strictSups.filter fun p =>
        !strictSups.any fun mid =>
          mid != p && (knownSups.getD mid {}).contains p && !(knownSups.getD p {}).contains mid
      let parents := if direct.isEmpty then [thing] else direct
      dpArr := dpArr.push (c, parents)
    return (eqGroups.toList, dpArr.toList)

/-- Subsumption pairs: every pair for an unsatisfiable class, the known subsumers otherwise. -/
def cbSubsArr (namedClasses : List IRI) (unsatFull : Std.HashSet IRI)
    (knownSups : Std.HashMap IRI (Std.HashSet IRI)) : Array (IRI × IRI) :=
  namedClasses.foldl (fun arr a =>
    if unsatFull.contains a then namedClasses.foldl (fun arr b => arr.push (a, b)) arr
    else (knownSups.getD a {}).fold (fun arr b => arr.push (a, b)) arr) #[]

/-- Build `ClassHierarchy` from exact `knownSups` + `unsatSet` in $O(|C| \cdot \text{deg}^2)$. -/
def buildCBHierarchy (namedClasses : List IRI)
    (knownSups : Std.HashMap IRI (Std.HashSet IRI)) (unsatSet : Std.HashSet IRI) : ClassHierarchy :=
  let unsat := namedClasses.filter fun c => c == nothing || unsatSet.contains c
  let unsatFull : Std.HashSet IRI := unsat.foldl (fun s c => s.insert c) {}
  let satClasses := namedClasses.filter fun c => !unsatFull.contains c
  let groups := cbGroups satClasses unsatFull knownSups
  { consistent := true
    classes := namedClasses
    unsatisfiable := unsat
    subsumptions := (cbSubsArr namedClasses unsatFull knownSups).toList
    equivalences := groups.1
    directParents := groups.2 }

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

/-- Zero-tableau kernel-verified complete classifier for pure Horn-$\mathcal{SHIQ}$ TBoxes.
    Returns `some h` iff:
    1. `o` is pure Horn-$\mathcal{SHIQ}$ (`norm.isPureHornSHIQ`),
    2. `checkCBSound norm cert w = true` (every derived subsumption/unsat is entailed),
    3. `checkCBCanonicalModel o m w = true` (`m` is a valid finite model of `o`), and
    4. every live named class `a` has a witness node `x_a` in `m` with `m.hasCls a x_a = true`
       and every class `b` true at `x_a` is already certified entailed from `a`.
    Returns `none` immediately on non-Horn ontologies or whenever any check does not close,
    falling back seamlessly to KP enhanced traversal. -/
def classifyHornCB (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8)
    (maxContexts : Nat := 16384) (maxCtxSize : Nat := 16) (maxLinks : Nat := 131072) :
    Option ClassHierarchy :=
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
      let mw := buildCBCanonicalModel o norm cert
      if !checkCBCanonicalModel o mw.1 numWorkers then none
      else
        let namedClassSet : Std.HashSet IRI := namedClasses.foldl (fun s c => s.insert c) {}
        let knownSups := cbKnownSups namedClasses namedClassSet (namedClassSet.contains thing)
          (extractNamedSubs norm cert)
        let unsatSet := cbUnsatSet namedClassSet cbUnsats
        -- Parallel O(|C| · deg) completeness coverage check
        let clsArr := namedClasses.toArray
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
  rw [checkCBSound_workers_eq, checkCBCanonicalModel_workers_eq]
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
  have hM : ∀ a b, Entails dm o [.subClassOf (.named a) (.named b)] → ∀ x, x < mw.1.numNodes →
      mw.1.hasCls a x = true → mw.1.hasCls b x = true := by
    intro a b he x hx ha
    obtain ⟨assign, hq⟩ := he _ (satisfies_models hsat)
    exact hq _ (List.mem_singleton_self _) ⟨x, hx⟩ ha
  have hnset : ∀ x, x ∈ NC.foldl (fun s c => s.insert c) ({} : Std.HashSet IRI) ↔ x ∈ NC := by
    intro x; rw [cb_mem_foldl_insert]; simp
  generalize hnsDef : NC.foldl (fun s c => s.insert c) ({} : Std.HashSet IRI) = nset at hcov hnset ⊢
  have hcov := (allRangePar_iff _ _ numWorkers).mp hcov
  have hcovA : ∀ a ∈ NC, cbCovers mw.1 mw.2 nset
      (cbUnsatSet nset (extractNamedUnsats (extractHornSHIQ o) cert))
      (cbKnownSups NC nset (nset.contains thing) (extractNamedSubs (extractHornSHIQ o) cert)) a = true := by
    intro a ha
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
    have := hcov idx (by simpa using hidx)
    simpa [List.getElem?_toArray, hidx] using this
  generalize hksDef : cbKnownSups NC nset (nset.contains thing)
    (extractNamedSubs (extractHornSHIQ o) cert) = ks at hcovA
  generalize husDef : cbUnsatSet nset (extractNamedUnsats (extractHornSHIQ o) cert) = us at hcovA
  have hKs : ∀ x y, y ∈ ks.getD x {} → y ∈ NC ∧ Entails dm o [.subClassOf (.named x) (.named y)] := by
    intro x y hy; rw [← hksDef] at hy; exact cbKnownSups_sound hnset hSubs hy
  have hUs : ∀ u ∈ us, Entails dm o [.subClassOf (.named u) (.named nothing)] := by
    intro u hu
    rw [← husDef] at hu
    rcases (mem_cbUnsatSet hu).2 with rfl | hu
    · rintro i ⟨assign, hs⟩
      exact ⟨assign, fun q hq => by rw [List.mem_singleton.mp hq]; exact fun _ h => h⟩
    · exact hUns u hu
  -- A live class: its witness node holds exactly known subsumers among the output classes.
  have hLive : ∀ a ∈ NC, a ≠ nothing → us.contains a = false →
      ¬ Entails dm o [.subClassOf (.named a) (.named nothing)] ∧
      ∀ b ∈ NC, Entails dm o [.subClassOf (.named a) (.named b)] → b ∈ ks.getD a {} := by
    intro a ha haN haU
    rcases cbCovers_spec (hcovA a ha) with hc | ⟨x, hx, hax, hall⟩
    · rcases hc with hc | hc
      · exact absurd hc haN
      · rw [haU] at hc; cases hc
    refine ⟨fun he => ?_, fun b hb he => ?_⟩
    · have := hM a nothing he x hx hax
      simp [CBCanonicalModel.hasCls] at this
      exact absurd this (by decide)
    · have hbx := hM a b he x hx hax
      by_cases hbT : b = thing
      · subst hbT
        have hT : nset.contains thing = true :=
          Std.HashSet.contains_iff_mem.mpr ((hnset _).mpr hb)
        rw [← hksDef]; exact thing_mem_cbKnownSups hT ha
      · by_cases hbN : b = nothing
        · subst hbN; simp [CBCanonicalModel.hasCls] at hbx
          exact absurd hbx (by decide)
        · have hbx' : (mw.1.nodeClasses.getD x {}).contains b = true := by
            simpa [CBCanonicalModel.hasCls, hbT, hbN] using hbx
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
  have hsatO : Satisfiable dm o := ⟨_, satisfies_models hsat⟩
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

end Sabrina.OWL2.HornCB
