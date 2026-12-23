import Sabrina.Calculi.Saturation.Horn.Worklist.State

/-! The rules for at-mosts `A ⊑ ≤1 s.B`: neighbours that count towards one are the same individual. -/

namespace Sabrina.OWL2.HornCB.HornState

open Sabrina.OWL2

/-- The at-most `≤1 s.b` of context `h`, from axiom `ax` and the fact `sf` that `h` has its left side. -/
structure ActiveMax where
  h : Nat
  s : Nat
  b : Nat
  ax : Nat
  sf : Nat

@[inline] private def ActiveMax.key (m : ActiveMax) : Nat × Nat × Nat := (m.h, m.s, m.b)

/-- Link `m.h` to `k` over the role of `moved`, because `moved` and `into` are the same individual. -/
private def addMerged (ix : HornIndex) (st : HornState) (m : ActiveMax) (moved into : CountedLink) (k : Nat) :
    HornState :=
  let rank := max (st.subRank m.sf)
    (max (max (st.linkRank moved.l) (st.linkRank into.l)) (max (st.subRank moved.sf) (st.subRank into.sf)))
  st.addLink ix m.h moved.r k (rank + 1)
    (.siblingMerge m.ax m.sf moved.l moved.rf moved.sf into.l into.rf into.sf)

/-- Make `rep` the neighbour that stands for all counted by `m`, and link `m.h` to it over their roles. -/
private def setRep (ix : HornIndex) (st0 : HornState) (m : ActiveMax) (rep : CountedLink) : HornState := Id.run do
  let mut st := { st0 with maxRep := st0.maxRep.insert m.key rep }
  for old in st.maxRoles.getD m.key #[] do
    if !ix.isSub rep.r old.r then st := st.addMerged ix m old rep rep.k
  return st

/-- `new` counts towards `m`: merge it with the neighbour that stands for the earlier ones, into whichever
of the two contexts covers the other, or into their union. -/
def mergeSibling (ix : HornIndex) (st0 : HornState) (m : ActiveMax) (new : CountedLink) : HornState := Id.run do
  let mut st := st0
  let some rep := st.maxRep[m.key]?
    | return { st with maxRep := st.maxRep.insert m.key new, maxRoles := st.maxRoles.insert m.key #[new] }
  let roles := st.maxRoles.getD m.key #[]
  if !roles.any (·.r == new.r) then st := { st with maxRoles := st.maxRoles.insert m.key (roles.push new) }
  if new.k == rep.k || st.linkFacts.size ≥ ix.maxLinks then return st
  if st.covers new.k rep.k then return st.setRep ix m new
  if st.covers rep.k new.k then
    return if ix.isSub rep.r new.r then st else st.addMerged ix m new rep rep.k
  let (k?, st') := st.context ix (mergeSortedUnique st.contexts[rep.k]! st.contexts[new.k]!)
  st := st'
  let some k := k? | return st
  st := st.addMerged ix m rep new k
  if m.b != 0 then
    return if ix.isSub rep.r new.r then st else st.addMerged ix m new rep k
  -- Every context is in `owl:Thing`, so the union counts too, and stands for all from now on.
  -- The link just made is the last one. Comparing sizes from before and after instead would keep the old array
  -- alive during the merge, which then copies it.
  let last := st.linkFacts.size - 1
  let link? : Option (Nat × Nat × Nat) :=
    if (st.linkFacts[last]?).any fun f => f.h == m.h && f.r == rep.r && f.k == k then some (rep.r, rep.rf, last)
    else do
      let (r, _, l) ← (st.outLinks[m.h]!).find? fun (r, k', _) => k' == k && ix.isSub r m.s
      return (r, ← ix.roleFactMap[(r, m.s)]?, l)
  let some (r, rf, l) := link? | return st
  return st.setRep ix m { r, rf, k, l, sf := st.ctxTopIdx[k]! }

/-- Contexts `parent` and `child.k` both count towards `m`, the first because it links to `m.h`. So they are the
same individual: the parent has the classes of the child, and the role back to it. -/
def mergeParent (ix : HornIndex) (st0 : HornState) (m : ActiveMax) (parent child : CountedLink) :
    HornState := Id.run do
  let mut st := st0
  let rank := max (st.subRank m.sf)
    (max (max (st.linkRank parent.l) (st.linkRank child.l)) (max (st.subRank parent.sf) (st.subRank child.sf)))
  let back := invRole child.r
  if back < ix.nRoles && !ix.isSub parent.r back then
    st := st.addLink ix parent.k back m.h (rank + 1)
      (.parentInv m.ax parent.l parent.rf parent.sf m.sf child.l child.rf child.sf)
  for (c, sf) in st.ctxSubList[child.k]! do
    if !st.has parent.k c then
      st := st.addSub ix parent.k c (max rank (st.subRank sf) + 1)
        (.parentMerge m.ax parent.l parent.rf parent.sf m.sf child.l child.rf child.sf sf)
  return st

/-- The entry `(k, l, rf)` of a link index as a link that `m` counts, if `k` is in `m.b`. -/
@[inline] private def counted? (st : HornState) (b : Nat) : Nat × Nat × Nat → Option CountedLink
  | (k, l, rf) => (st.fact? k b).map fun sf => { r := st.linkFacts[l]!.r, rf, k, l, sf }

/-- Merge `child` with every parent that `m` counts. -/
def mergeIntoParents (ix : HornIndex) (st0 : HornState) (m : ActiveMax) (child : CountedLink) :
    HornState := Id.run do
  let mut st := st0
  for e in (st.inLinksByFuncS[m.h]!).getD m.s #[] do
    if let some parent := st.counted? m.b e then st := st.mergeParent ix m parent child
  return st

/-- Merge every child that `m` counts with `parent`. -/
def mergeIntoParent (ix : HornIndex) (st0 : HornState) (m : ActiveMax) (parent : CountedLink) :
    HornState := Id.run do
  let mut st := st0
  for e in (st.outLinksByFuncS[m.h]!).getD m.s #[] do
    if let some child := st.counted? m.b e then st := st.mergeParent ix m parent child
  return st

/-- At-most `m` became active: merge the neighbours that it counts. -/
def activateMax (ix : HornIndex) (st0 : HornState) (m : ActiveMax) : HornState := Id.run do
  let mut st := st0
  if m.s ≥ ix.nRoles then return st
  let mut siblings : Array CountedLink := #[]
  let byRole := st.outLinksByR[m.h]!
  for (r, rf) in ix.roleSubs[m.s]! do
    for (k, l) in byRole.getD r #[] do
      if let some sf := st.fact? k m.b then siblings := siblings.push { r, rf, k, l, sf }
  for new in siblings do st := st.mergeSibling ix m new
  if (st.outLinksByFuncS[m.h]!).isEmpty then return st
  for e in (st.inLinksByFuncS[m.h]!).getD m.s #[] do
    if let some parent := st.counted? m.b e then st := st.mergeIntoParent ix m parent
  return st

/-- Context `h` got the class `c` (fact `sf`) that at-mosts count: merge `h` with the other neighbours that
they count, at each context where `h` is a child or a parent. -/
def countNeighbour (ix : HornIndex) (st0 : HornState) (h c sf : Nat) : HornState := Id.run do
  let mut st := st0
  for (mid, r, l) in st.inMaxLinks[h]! do
    for (s, rf) in ix.roleSups[r]! do
      if s < ix.nRoles && ix.hasMaxOneOnRole[s]! then
        for (ax, sfA, b) in st.maxOnesAt ix mid s do
          if b == c then
            let m : ActiveMax := { h := mid, s, b, ax, sf := sfA }
            let child : CountedLink := { r, rf, k := h, l, sf }
            st := (st.mergeSibling ix m child).mergeIntoParents ix m child
  for (r, mid, l) in st.outLinks[h]! do
    if r < ix.nRoles && !(st.outLinksByFuncS[mid]!).isEmpty then
      for (sInv, rf) in ix.roleSups[r]! do
        let s := invRole sInv
        if s < ix.nRoles && ix.hasMaxOneOnRole[s]! && (st.outLinksByFuncS[mid]!).contains s then
          for (ax, sfA, b) in st.maxOnesAt ix mid s do
            if b == c then
              st := st.mergeIntoParent ix { h := mid, s, b, ax, sf := sfA } { r, rf, k := h, l, sf }
  return st

/-- Pass a new class `c` of `h` (fact `sf`) on to the parents that `h` was merged with. -/
def passToMergedParents (ix : HornIndex) (st0 : HornState) (h c sf : Nat) : HornState := Id.run do
  let mut st := st0
  for (mid, r, l) in st.inMaxLinks[h]! do
    if (st.inLinksByFuncS[mid]!).isEmpty then continue
    for (s, rf) in ix.roleSups[r]! do
      if s < ix.nRoles && ix.hasMaxOneOnRole[s]! then
        let parents := (st.inLinksByFuncS[mid]!).getD s #[]
        if parents.isEmpty then continue
        for (ax, sfA, b) in st.maxOnesAt ix mid s do
          let some sfB := st.fact? h b | continue
          let rank := max (max (st.subRank sf) (st.subRank sfA)) (max (st.linkRank l) (st.subRank sfB))
          for (parent, l1, rf1) in parents do
            if !st.has parent c then
              if let some sfP := st.fact? parent b then
                st := st.addSub ix parent c (max rank (max (st.linkRank l1) (st.subRank sfP)) + 1)
                  (.parentMerge ax l1 rf1 sfP sfA l rf sfB sf)
  return st

/-- The at-most rules for a new class `c` of context `h`. -/
def applyMaxToLabel (ix : HornIndex) (st0 : HornState) (h c sf : Nat) : HornState := Id.run do
  let mut st := st0
  for (ax, s, b) in ix.maxOneByA[c]! do
    st := { st with ctxMaxOnes := pushAt st.ctxMaxOnes h s (ax, sf, b) }
    st := st.activateMax ix { h, s, b, ax, sf }
  if ix.isMaxFiller[c]! then st := st.countNeighbour ix h c sf
  return st.passToMergedParents ix h c sf

/-- The at-most rules for a new link `l`, `h -r→ k`. -/
def applyMaxToLink (ix : HornIndex) (st0 : HornState) (h r k l : Nat) : HornState := Id.run do
  let mut st := st0
  if ix.hasMaxOneSubRole[r]! then
    for (s, rf) in ix.roleSups[r]! do
      if s < ix.nRoles && ix.hasMaxOneOnRole[s]! then
        for (ax, sfA, b) in st.maxOnesAt ix h s do
          if let some sf := st.fact? k b then
            let m : ActiveMax := { h, s, b, ax, sf := sfA }
            let child : CountedLink := { r, rf, k, l, sf }
            st := (st.mergeSibling ix m child).mergeIntoParents ix m child
  if (st.outLinksByFuncS[k]!).isEmpty then return st
  for (sInv, rf) in ix.roleSups[r]! do
    let s := invRole sInv
    if s < ix.nRoles && ix.hasMaxOneOnRole[s]! && (st.outLinksByFuncS[k]!).contains s then
      for (ax, sfA, b) in st.maxOnesAt ix k s do
        if let some sf := st.fact? h b then
          st := st.mergeIntoParent ix { h := k, s, b, ax, sf := sfA } { r, rf, k := h, l, sf }
  return st

end Sabrina.OWL2.HornCB.HornState
