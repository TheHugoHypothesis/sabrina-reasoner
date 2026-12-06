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

/-- Build `ClassHierarchy` from exact `knownSups` + `unsatSet` in $O(|C| \cdot \text{deg}^2)$. -/
private def buildCBHierarchy (namedClasses : List IRI)
    (knownSups : Std.HashMap IRI (Std.HashSet IRI)) (unsatSet : Std.HashSet IRI) : ClassHierarchy := Id.run do
  let unsat := namedClasses.filter fun c => c == nothing || unsatSet.contains c
  let unsatFull : Std.HashSet IRI := unsat.foldl (fun s c => s.insert c) {}
  let satClasses := namedClasses.filter fun c => !unsatFull.contains c
  let mut subsArr : Array (IRI × IRI) := #[]
  for a in namedClasses do
    if unsatFull.contains a then
      for b in namedClasses do
        subsArr := subsArr.push (a, b)
    else
      let ks := knownSups.getD a {}
      for b in ks do
        subsArr := subsArr.push (a, b)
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
  return {
    consistent := true
    classes := namedClasses
    unsatisfiable := unsat
    subsumptions := subsArr.toList
    equivalences := eqGroups.toList
    directParents := dpArr.toList
  }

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
      let (m, witnessNode) := buildCBCanonicalModel o norm cert
      if !checkCBCanonicalModel o m numWorkers then none
      else
        let namedClassSet : Std.HashSet IRI := namedClasses.foldl (fun s c => s.insert c) {}
        let hasThing := namedClassSet.contains thing
        let cbSubs := extractNamedSubs norm cert
        let unsatSet : Std.HashSet IRI :=
          cbUnsats.foldl (fun s u => if namedClassSet.contains u then s.insert u else s)
            (if namedClassSet.contains nothing then ({} : Std.HashSet IRI).insert nothing else {})
        let knownSups : Std.HashMap IRI (Std.HashSet IRI) := Id.run do
          let mut ks : Std.HashMap IRI (Std.HashSet IRI) := {}
          for a in namedClasses do
            let mut s : Std.HashSet IRI := ({} : Std.HashSet IRI).insert a
            if hasThing then s := s.insert thing
            ks := ks.insert a s
          for (a, b) in cbSubs do
            if namedClassSet.contains a && namedClassSet.contains b then
              ks := ks.alter a (fun o => some ((o.getD {}).insert b))
          return ks
        -- Parallel O(|C| · deg) completeness coverage check
        let clsArr := namedClasses.toArray
        let covered := allRangePar clsArr.size (fun idx =>
          match clsArr[idx]? with
          | none => false
          | some a =>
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
                  !namedClassSet.contains b || ksA.contains b) numWorkers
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


end Sabrina.OWL2.HornCB
