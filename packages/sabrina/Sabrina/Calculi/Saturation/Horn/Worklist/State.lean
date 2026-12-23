import Sabrina.Calculi.Saturation.Horn.Worklist.Index

/-! The state of Horn saturation, and its elementary updates. -/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2

def insertSortedUnique (xs : Array Nat) (v : Nat) : Array Nat := Id.run do
  let n := xs.size
  let mut lo : Nat := 0
  let mut hi : Nat := n
  while lo < hi do
    let mid := (lo + hi) / 2
    let x := xs[mid]!
    if x == v then return xs
    else if x < v then lo := mid + 1
    else hi := mid
  let mut out : Array Nat := Array.mkEmpty (n + 1)
  for i in [0:lo] do
    out := out.push xs[i]!
  out := out.push v
  for i in [lo:n] do
    out := out.push xs[i]!
  return out

def mergeSortedUnique (xs : Array Nat) (ys : Array Nat) : Array Nat := Id.run do
  let nx := xs.size
  let ny := ys.size
  if ny == 0 then return xs
  if nx == 0 then return ys
  let mut out : Array Nat := Array.mkEmpty (nx + ny)
  let mut i : Nat := 0
  let mut j : Nat := 0
  while i < nx && j < ny do
    let x := xs[i]!
    let y := ys[j]!
    if x < y then
      out := out.push x; i := i + 1
    else if y < x then
      out := out.push y; j := j + 1
    else
      out := out.push x; i := i + 1; j := j + 1
  while i < nx do
    out := out.push xs[i]!; i := i + 1
  while j < ny do
    out := out.push ys[j]!; j := j + 1
  return out

/-- A neighbour of a context that counts towards an at-most `≤1 s.b` there: reached over role `r ⊑ s`
(role fact `rf`) by link `l`, with `sf` the fact that it is in `b`. -/
structure CountedLink where
  r : Nat
  rf : Nat
  k : Nat
  l : Nat
  sf : Nat
  deriving Inhabited

/-- Contexts, the facts derived so far, and the queues. Arrays named `ctx…`, `in…` and `out…` are indexed by
context. A label `(h, c)` stands for the fact `⋀ contexts[h] ⊑ c`. -/
structure HornState where
  contexts : Array (Array Nat) := #[]
  ctxMap : Std.HashMap (Array Nat) Nat := {}
  subFacts : Array SubFact := #[]
  linkFacts : Array LinkFact := #[]
  /-- The derived classes of each context, with the index of the fact. -/
  ctxSubIdx : Array (Std.HashMap Nat Nat) := #[]
  ctxSubList : Array (Array (Nat × Nat)) := #[]
  /-- The fact that the context is in `owl:Thing`. -/
  ctxTopIdx : Array Nat := #[]
  /-- Active universals, left existentials and at-mosts by role, as `(axiom, label fact, class)`. -/
  ctxAlls : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))) := #[]
  ctxExLeft : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))) := #[]
  ctxMaxOnes : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))) := #[]
  /-- Links as `(role, target, link)` and `(source, role, link)`, and the same by role. -/
  outLinks : Array (Array (Nat × Nat × Nat)) := #[]
  inLinks : Array (Array (Nat × Nat × Nat)) := #[]
  outLinksByR : Array (Std.HashMap Nat (Array (Nat × Nat))) := #[]
  inLinksByR : Array (Std.HashMap Nat (Array (Nat × Nat))) := #[]
  outLinkRoles : Array (Array Nat) := #[]
  inLinkRoles : Array (Array Nat) := #[]
  /-- Incoming links on roles below one that an at-most counts on. -/
  inMaxLinks : Array (Array (Nat × Nat × Nat)) := #[]
  /-- Links by the counted role `s` above them, as `(context, link, role fact)`. Incoming ones are indexed
  by the role that leads back. -/
  inLinksByFuncS : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))) := #[]
  outLinksByFuncS : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))) := #[]
  linkSet : Std.HashSet (Nat × Nat × Nat) := {}
  linkRolesHK : Std.HashMap (Nat × Nat) (Array Nat) := {}
  /-- Links replaced by one to a stronger context. -/
  supersededLink : Array Bool := #[]
  /-- For an at-most `≤1 s.b` of context `h`, by `(h, s, b)`: the neighbour that all others are merged
  into, and one counted link per role. Merging into one neighbour takes linearly many contexts. -/
  maxRep : Std.HashMap (Nat × Nat × Nat) CountedLink := {}
  maxRoles : Std.HashMap (Nat × Nat × Nat) (Array CountedLink) := {}
  subQueue : Array Nat := #[]
  subHead : Nat := 0
  linkQueue : Array Nat := #[]
  linkHead : Nat := 0
  exQueue : Array Nat := #[]
  exHead : Nat := 0
  /-- Links, `(context, role)` pairs, and contexts whose universals may strengthen link targets. -/
  pendingAllLinks : Array Nat := #[]
  allPropQueue : Array (Nat × Nat) := #[]
  allPropInQ : Std.HashSet (Nat × Nat) := {}
  lazyWakeQueue : Array Nat := #[]
  lazyWakeInQ : Std.HashSet Nat := {}
  /-- Links before this one were composed with their neighbours by role chains. -/
  chainHead : Nat := 0

namespace HornState

@[inline] def has (st : HornState) (h c : Nat) : Bool := (st.ctxSubIdx[h]!).contains c

/-- The fact that context `h` is in `c`. -/
@[inline] def fact? (st : HornState) (h c : Nat) : Option Nat := (st.ctxSubIdx[h]!)[c]?

@[inline] def subRank (st : HornState) (sf : Nat) : Nat := st.subFacts[sf]!.rank

@[inline] def linkRank (st : HornState) (l : Nat) : Nat := st.linkFacts[l]!.rank

@[inline] def superseded (st : HornState) (l : Nat) : Bool := st.supersededLink.getD l false

/-- `addSub` for a class `c` that is not yet known. -/
def addNewSub (ix : HornIndex) (st : HornState) (h c rank : Nat) (just : SubJust) : HornState :=
  let sf := st.subFacts.size
  { st with
    subFacts := st.subFacts.push { h, c, rank, just }
    ctxSubIdx := st.ctxSubIdx.modify h (·.insert c sf)
    ctxSubList := st.ctxSubList.modify h (·.push (c, sf))
    subQueue := st.subQueue.push sf
    exQueue := if c < ix.nCls && !(ix.exRightByA[c]!).isEmpty then st.exQueue.push sf else st.exQueue }

/-- Derive that context `h` is in `c`. Most calls find it known already, so this check is inlined: the
justification is then built only when it is needed. -/
@[inline] def addSub (ix : HornIndex) (st : HornState) (h c rank : Nat) (just : SubJust) : HornState :=
  if st.has h c then st else st.addNewSub ix h c rank just

@[inline] def pushAt (idx : Array (Std.HashMap Nat (Array α))) (h key : Nat) (x : α) :
    Array (Std.HashMap Nat (Array α)) :=
  idx.modify h fun m => m.alter key fun o => some ((o.getD #[]).push x)

/-- Index link `l` for the at-mosts that count it, seen from either end. -/
private def indexForMax (ix : HornIndex) (st : HornState) (h r k l : Nat) : HornState := Id.run do
  let mut st := st
  if !ix.hasMaxOne || r ≥ ix.nRoles then return st
  if ix.hasMaxOneSubRole[r]! then st := { st with inMaxLinks := st.inMaxLinks.modify k (·.push (h, r, l)) }
  for (sup, rf) in ix.roleSups[r]! do
    if sup < ix.nRoles && ix.hasMaxOneOnRole[sup]! then
      st := { st with outLinksByFuncS := pushAt st.outLinksByFuncS h sup (k, l, rf) }
    let s := invRole sup
    if s < ix.nRoles && ix.hasMaxOneOnRole[s]! then
      st := { st with inLinksByFuncS := pushAt st.inLinksByFuncS k s (h, l, rf) }
  return st

/-- Derive the link `h -r→ k`, unless one on a sub-role exists or the links are used up. -/
def addLink (ix : HornIndex) (st : HornState) (h r k rank : Nat) (just : LinkJust) : HornState :=
  if st.linkFacts.size ≥ ix.maxLinks || st.linkSet.contains (h, r, k) then st
  else
    let existing := st.linkRolesHK.getD (h, k) #[]
    if existing.any (ix.isSub · r) then st
    else
      let l := st.linkFacts.size
      let newOut := !(st.outLinksByR[h]!).contains r
      let newIn := !(st.inLinksByR[k]!).contains r
      let st := { st with
        linkFacts := st.linkFacts.push { h, r, k, rank, just }
        outLinks := st.outLinks.modify h (·.push (r, k, l))
        inLinks := st.inLinks.modify k (·.push (h, r, l))
        outLinksByR := pushAt st.outLinksByR h r (k, l)
        inLinksByR := pushAt st.inLinksByR k r (h, l)
        outLinkRoles := if newOut then st.outLinkRoles.modify h (·.push r) else st.outLinkRoles
        inLinkRoles := if newIn then st.inLinkRoles.modify k (·.push r) else st.inLinkRoles
        linkSet := st.linkSet.insert (h, r, k)
        linkRolesHK := st.linkRolesHK.insert (h, k) (existing.push r)
        linkQueue := st.linkQueue.push l }
      st.indexForMax ix h r k l

/-- The context of the sorted classes `elems`, made now if it is new and there is room. -/
def context (ix : HornIndex) (st0 : HornState) (elems : Array Nat) : Option Nat × HornState := Id.run do
  let mut st := st0
  if let some h := st.ctxMap[elems]? then return (some h, st)
  if st.contexts.size ≥ ix.maxContexts || elems.size > ix.maxCtxSize then return (none, st)
  let h := st.contexts.size
  let top := st.subFacts.size
  st := { st with
    contexts := st.contexts.push elems
    ctxMap := st.ctxMap.insert elems h
    ctxSubIdx := st.ctxSubIdx.push {}
    ctxSubList := st.ctxSubList.push #[]
    ctxTopIdx := st.ctxTopIdx.push top
    ctxAlls := st.ctxAlls.push {}
    ctxExLeft := st.ctxExLeft.push {}
    ctxMaxOnes := st.ctxMaxOnes.push {}
    outLinks := st.outLinks.push #[]
    inLinks := st.inLinks.push #[]
    outLinksByR := st.outLinksByR.push {}
    inLinksByR := st.inLinksByR.push {}
    outLinkRoles := st.outLinkRoles.push #[]
    inLinkRoles := st.inLinkRoles.push #[]
    inMaxLinks := st.inMaxLinks.push #[]
    inLinksByFuncS := st.inLinksByFuncS.push {}
    outLinksByFuncS := st.outLinksByFuncS.push {} }
  -- `owl:Thing` comes first, so that its fact is `top`.
  st := st.addSub ix h 0 0 .top
  for pos in [0:elems.size] do
    st := st.addSub ix h elems[pos]! 0 (.inCtx pos)
  for (axIdx, rhs) in ix.emptySubs do
    st := st.addSub ix h rhs 1 (.conj axIdx #[])
  for (reflAx, rf, allAx, d) in ix.globalReflD do
    st := st.addSub ix h d 1 (.reflAll reflAx rf allAx top)
  for (reflAx, r) in ix.reflRoleAxs do
    st := st.addLink ix h r h 0 (.reflLink reflAx (ix.roleFactMap.getD (r, r) 0))
  return (some h, st)

/-- Whether every class of context `k` is derived in context `h`. -/
@[inline] def covers (st : HornState) (h k : Nat) : Bool := (st.contexts[k]!).all (st.has h)

/-- The at-mosts `≤1 s.b` of context `h`, as `(axiom, label fact, b)`. -/
def maxOnesAt (ix : HornIndex) (st : HornState) (h s : Nat) : Array (Nat × Nat × Nat) :=
  let top := st.ctxTopIdx[h]!
  let global := if s < ix.nRoles then (ix.globalMaxByRole[s]!).map fun (ax, b) => (ax, top, b) else #[]
  let own := (st.ctxMaxOnes[h]!).getD s #[]
  if global.isEmpty then own else if own.isEmpty then global else global ++ own

/-- Derive `c` in every context with an `s`-link into `h`, where fact `sf` of `h` justifies it. -/
@[inline] def addSubToSources (ix : HornIndex) (st0 : HornState) (h s c sf : Nat)
    (just : (link roleFact : Nat) → SubJust) : HornState := Id.run do
  let mut st := st0
  if s ≥ ix.nRoles then return st
  let roles := st.inLinkRoles[h]!
  if roles.isEmpty then return st
  let rk := st.subRank sf
  let byRole := st.inLinksByR[h]!
  let below := ix.roleSubs[s]!
  if roles.size ≤ below.size then
    for r in roles do
      if let some rf := ix.roleFactMap[(r, s)]? then
        for (h', l) in byRole.getD r #[] do
          st := st.addSub ix h' c (max rk (st.linkRank l) + 1) (just l rf)
  else
    for (r, rf) in below do
      for (h', l) in byRole.getD r #[] do
        st := st.addSub ix h' c (max rk (st.linkRank l) + 1) (just l rf)
  return st

end HornState

end Sabrina.OWL2.HornCB
