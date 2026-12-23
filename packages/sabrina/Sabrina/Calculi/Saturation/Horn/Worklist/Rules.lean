import Sabrina.Calculi.Saturation.Horn.Worklist.AtMost

/-! The rules of Horn saturation, one function for each kind of queue entry. -/

namespace Sabrina.OWL2.HornCB.HornState

open Sabrina.OWL2

/-- Conjunctions on the left: `c` with the other classes of `h`. -/
def applyConjunctions (ix : HornIndex) (st0 : HornState) (h c sf : Nat) : HornState := Id.run do
  let mut st := st0
  let rk := st.subRank sf
  for (ax, rhs) in ix.unarySubs[c]! do
    st := st.addSub ix h rhs (rk + 1) (.conj ax #[sf])
  for (ax, other, rhs, isFirst) in ix.binConjWatch[c]! do
    if !st.has h rhs then
      if let some sfO := st.fact? h other then
        st := st.addSub ix h rhs (max rk (st.subRank sfO) + 1)
          (.conj ax (if isFirst then #[sf, sfO] else #[sfO, sf]))
  for ax in ix.multiConjWatch[c]! do
    if let .sub lhs rhs := ix.norm.axioms[ax]! then
      if !st.has h rhs && lhs.all (st.has h) then
        let prems := lhs.filterMap (st.fact? h)
        let rank := prems.foldl (fun acc p => max acc (st.subRank p)) rk
        st := st.addSub ix h rhs (rank + 1) (.conj ax prems)
  return st

/-- `c ⊑ ∀s.d` in `h`: inverse links pass `d` on at once. Outgoing links wait until all universals of `h` are
known, so that their targets grow once and not once per universal. -/
def applyUniversals (ix : HornIndex) (st0 : HornState) (h c sf : Nat) : HornState := Id.run do
  let mut st := st0
  for (ax, s, d) in ix.allRightByA[c]! do
    st := { st with ctxAlls := pushAt st.ctxAlls h s (ax, sf, d) }
    if let some (reflAx, rf) := ix.reflSupWitness[s]? then
      st := st.addSub ix h d (st.subRank sf + 1) (.reflAll reflAx rf ax sf)
    if s < ix.nRoles && !(st.outLinks[h]!).isEmpty && !st.allPropInQ.contains (h, s) then
      st := { st with allPropInQ := st.allPropInQ.insert (h, s), allPropQueue := st.allPropQueue.push (h, s) }
    st := st.addSubToSources ix h (invRole s) d sf (.invAll ax · · sf)
  return st

/-- Everything that follows from the label fact `sf`. -/
def applyLabel (ix : HornIndex) (st0 : HornState) (sf : Nat) : HornState := Id.run do
  let mut st := st0
  let { h, c, rank, .. } := st.subFacts[sf]!
  if c == 1 then
    for (h', _, l) in st.inLinks[h]! do
      st := st.addSub ix h' 1 (max rank (st.linkRank l) + 1) (.botLink l sf)
  if c ≥ ix.nCls then return st
  st := st.applyConjunctions ix h c sf
  st := st.applyUniversals ix h c sf
  for (ax, s, b) in ix.exLeftByA[c]! do
    st := { st with ctxExLeft := pushAt st.ctxExLeft h s (ax, sf, b) }
    st := st.addSubToSources ix h s b sf (.exElim ax · · sf)
  if !(ix.lazyCoConjRoles[c]!).isEmpty && !(st.inLinks[h]!).isEmpty && !st.lazyWakeInQ.contains h then
    st := { st with lazyWakeInQ := st.lazyWakeInQ.insert h, lazyWakeQueue := st.lazyWakeQueue.push h }
  if ix.hasMaxOne then st := st.applyMaxToLabel ix h c sf
  return st

/-- `c ⊑ ∃r.b` in `h`: link to the context of `b` alone. Universals strengthen the target later. -/
def applyExistentials (ix : HornIndex) (st0 : HornState) (sf : Nat) : HornState := Id.run do
  let mut st := st0
  let { h, c, rank, .. } := st.subFacts[sf]!
  if st.has h 1 then return st
  for (ax, r, b) in ix.exRightByA[c]! do
    if r < ix.nRoles && st.linkFacts.size < ix.maxLinks then
      let (k?, st') := st.context ix #[b]
      st := st'
      if let some k := k? then st := st.addLink ix h r k (rank + 1) (.exIntro ax sf #[])
  return st

/-- Everything that follows from link `l`, except universals from its source and role chains. -/
def applyLink (ix : HornIndex) (st0 : HornState) (l : Nat) : HornState := Id.run do
  let mut st := st0
  let { h, r, k, rank, .. } := st.linkFacts[l]!
  if let some sfBot := st.fact? k 1 then
    st := st.addSub ix h 1 (max rank (st.subRank sfBot) + 1) (.botLink l sfBot)
  if r ≥ ix.nRoles then return st
  if !st.superseded l then st := { st with pendingAllLinks := st.pendingAllLinks.push l }
  let top := st.ctxTopIdx[k]!
  let alls := st.ctxAlls[k]!
  let exLeft := st.ctxExLeft[k]!
  for (s, rf) in ix.roleSups[r]! do
    let sInv := invRole s
    if sInv < ix.nRoles then
      for (ax, d) in ix.globalAllByRole[sInv]! do
        st := st.addSub ix h d (rank + 1) (.invAll ax l rf top)
      for (ax, sf, d) in alls.getD sInv #[] do
        st := st.addSub ix h d (max rank (st.subRank sf) + 1) (.invAll ax l rf sf)
    for (ax, sf, b) in exLeft.getD s #[] do
      st := st.addSub ix h b (max rank (st.subRank sf) + 1) (.exElim ax l rf sf)
  if ix.hasMaxOne then st := st.applyMaxToLink ix h r k l
  return st

/-- The links whose targets may have to grow: new ones, those of contexts with new universals, and those
into contexts where a lazy target may now complete a conjunction. -/
def linksToStrengthen (ix : HornIndex) (st : HornState) : Array Nat := Id.run do
  let mut links : Array Nat := #[]
  for l in st.pendingAllLinks do links := links.push l
  for (h, s) in st.allPropQueue do
    if !st.has h 1 then
      let roles := st.outLinkRoles[h]!
      let below := ix.roleSubs[s]!
      let byRole := st.outLinksByR[h]!
      if roles.size ≤ below.size then
        for r in roles do
          if ix.isSub r s then
            for (_, l) in byRole.getD r #[] do links := links.push l
      else
        for (r, _) in below do
          for (_, l) in byRole.getD r #[] do links := links.push l
  for k in st.lazyWakeQueue do
    if !st.has k 1 then
      for (_, _, l) in st.inLinks[k]! do links := links.push l
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Nat := #[]
  for l in links do
    if !st.superseded l && !seen.contains l then
      seen := seen.insert l
      out := out.push l
  return out

/-- Replace the target of link `l` by one that also has what the universals of the source ask of it. -/
def strengthenLink (ix : HornIndex) (st0 : HornState) (l : Nat) : HornState := Id.run do
  let mut st := st0
  let { h, r, k, rank, .. } := st.linkFacts[l]!
  if r ≥ ix.nRoles || st.has h 1 || st.has k 1 then return st
  let known := st.ctxSubIdx[k]!
  let top := st.ctxTopIdx[h]!
  let alls := st.ctxAlls[h]!
  let mut extra : Array Nat := #[]
  let mut prems : Array (Nat × Nat × Nat) := #[]
  let mut maxRank := rank
  for (s, rf) in ix.roleSups[r]! do
    for (ax, d) in ix.globalAllByRole[s]! do
      if !known.contains d && ix.isUsefulIn known d && !extra.contains d then
        extra := insertSortedUnique extra d
        prems := prems.push (ax, top, rf)
    for (ax, sf, d) in alls.getD s #[] do
      if !known.contains d && ix.isUsefulIn known d && !extra.contains d then
        extra := insertSortedUnique extra d
        prems := prems.push (ax, sf, rf)
        maxRank := max maxRank (st.subRank sf)
  if extra.isEmpty then return st
  let (k?, st') := st.context ix (mergeSortedUnique st.contexts[k]! extra)
  st := st'
  let some kNew := k? | return st
  st := st.addLink ix h r kNew (maxRank + 1) (.allProp l prems)
  if kNew != k then
    let mut superseded := st.supersededLink
    st := { st with supersededLink := #[] }
    while superseded.size < st.linkFacts.size do superseded := superseded.push false
    st := { st with supersededLink := superseded.set! l true }
  return st

/-- Let universals strengthen the targets of links, for everything that is waiting. -/
def strengthenLinks (ix : HornIndex) (st0 : HornState) : HornState := Id.run do
  let links := st0.linksToStrengthen ix
  let mut st := { st0 with
    pendingAllLinks := #[], allPropQueue := #[], allPropInQ := {}, lazyWakeQueue := #[], lazyWakeInQ := {} }
  for l in links do
    if st.linkFacts.size ≥ ix.maxLinks then break
    if !st.superseded l then st := st.strengthenLink ix l
  return st

/-- Compose link `l` with the links after and before it by role chains that lead to a useful role. -/
def applyChains (ix : HornIndex) (st0 : HornState) (l : Nat) : HornState := Id.run do
  let mut st := st0
  if st.superseded l then return st
  let { h, r, k, rank, .. } := st.linkFacts[l]!
  if r ≥ ix.nRoles || h == k || st.linkFacts.size ≥ ix.maxLinks then return st
  for (s1, rf1) in ix.roleSups[r]! do
    for (ax, s2, s) in ix.chainsByS1[s1]! do
      if s < ix.nRoles && ix.usefulRole[s]! && s2 < ix.nRoles then
        let next := st.outLinksByR[k]!
        for (r2, rf2) in ix.roleSubs[s2]! do
          for (k2, l2) in next.getD r2 #[] do
            if k != k2 && !st.superseded l2 then
              st := st.addLink ix h s k2 (max rank (st.linkRank l2) + 1) (.chainComp ax l rf1 l2 rf2)
  for (s2, rf2) in ix.roleSups[r]! do
    for (ax, s1, s) in ix.chainsByS2[s2]! do
      if s < ix.nRoles && ix.usefulRole[s]! && s1 < ix.nRoles then
        let prev := st.inLinksByR[h]!
        for (r1, rf1) in ix.roleSubs[s1]! do
          for (h1, l1) in prev.getD r1 #[] do
            if h1 != h && !st.superseded l1 then
              st := st.addLink ix h1 s k (max rank (st.linkRank l1) + 1) (.chainComp ax l1 rf1 l rf2)
  return st

end Sabrina.OWL2.HornCB.HornState
