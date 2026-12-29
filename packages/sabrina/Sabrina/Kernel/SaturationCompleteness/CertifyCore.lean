import Sabrina.Kernel.SaturationCompleteness.Cardinality

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

/-! ### 8. Certified closure checking & combined soundness/completeness headlines -/

/-! #### 8.1 Executable check combinators -/

/-- `f i && … && f (i + rem - 1)`. Specialized: calling `f` as a closure counts references to everything it uses at every
    number, and with many threads on the same objects that cost more than the checks. -/
@[specialize] def allRangeAux (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i => if f i then allRangeAux f rem (i + 1) else false

@[inline] def allRange (n : Nat) (f : Nat → Bool) : Bool :=
  allRangeAux f n 0

/-- Parallel range check above threshold `thresh`, kernel-proved sound. The range is cut into about 64 pieces, many
    more than there are cores: the work is uneven (classes come first and have the long label lists), and with one
    piece per core the first piece took nearly all the time. -/
@[inline] def parAllRangeAt (thresh n : Nat) (f : Nat → Bool) : Bool :=
  if n < thresh then allRange n f
  else
    let c := n / 64 + 1
    let pieces := (List.range (n / c + 1)).map fun j =>
      Task.spawn fun _ => allRangeAux f (min c (n - j * c)) (j * c)
    pieces.all Task.get

/-- Parallel range check for large graphs (`n ≥ 2048`), kernel-proved sound. -/
@[inline] def parAllRangeC (n : Nat) (f : Nat → Bool) : Bool :=
  parAllRangeAt 2048 n f

@[inline] def allHashSet {α : Type} [BEq α] [Hashable α]
    (s : Std.HashSet α) (f : α → Bool) : Bool :=
  s.fold (fun acc x => acc && f x) true

@[inline] def allHashMap {κ ν : Type} [BEq κ] [Hashable κ]
    (m : Std.HashMap κ ν) (f : κ → ν → Bool) : Bool :=
  m.fold (fun acc k v => acc && f k v) true

/-- Parallel `HashSet` check (above 512 entries), kernel-proved sound. -/
@[inline] def parAllHashSet {α : Type} [BEq α] [Hashable α]
    (s : Std.HashSet α) (f : α → Bool) : Bool :=
  if s.size < 512 then allHashSet s f
  else
    let arr := s.toArray
    parAllRangeAt 512 arr.size fun i =>
      match arr[i]? with
      | some x => f x
      | none => true

/-- Parallel `HashMap` check (above 8 entries), kernel-proved sound. -/
@[inline] def parAllHashMap {κ ν : Type} [BEq κ] [Hashable κ]
    (m : Std.HashMap κ ν) (f : κ → ν → Bool) : Bool :=
  if m.size < 8 then allHashMap m f
  else
    let arr := m.toArray
    parAllRangeAt 8 arr.size fun i =>
      match arr[i]? with
      | some kv => f kv.1 kv.2
      | none => true

/-- Build a `Std.HashSet` indexing an array's elements for O(1) verified membership checks. -/
def arrayContainsSetC {α : Type} [BEq α] [Hashable α] (a : Array α) : Std.HashSet α :=
  a.foldl (fun s x => s.insert x) {}

def isActive (st : State) (crit : Array Bool) (v : Nat) : Bool :=
  decide (v < st.rep.size) && !crit.getD v false && !st.clashed.getD v false

abbrev mapPush {α β : Type} [BEq α] [Hashable α] (m : Std.HashMap α (Array β)) (k : α) (v : β) :
    Std.HashMap α (Array β) :=
  m.alter k fun o => some ((o.getD #[]).push v)

/-! #### 8.2 Certified `CoreProblem` checker -/

/-- Executable O(|problem|) verifier for `CoreProblem c`. -/
def certifyCoreProblem (c : CoreTBox p) : Bool :=
  let t := c.table
  let canonConcepts := allRange t.concepts.size fun j =>
    if h : j < t.concepts.size then t.lookup (t.concepts[j]'h) == some j else true
  let canonRoles := allRange t.roles.size fun r =>
    if h : r < t.roles.size then t.lookupRole (t.roles[r]'h) == some r else true
  let keysCore := p.keys.all fun k =>
    k.objProps.all (fun r => isCoreObjPropIRI r.1) &&
    k.dataProps.all isCoreDataPropIRI
  let chainsGe2 := p.chains.all fun ch => decide (ch.body.length ≥ 2)
  let chainsInterned := p.chains.all fun ch =>
    (t.lookupRole (ch.head, false)).isSome && (ch.body.mapM (fun r => t.lookupRole r)).isSome
  let rolesCore := allRange t.roles.size fun r => isCoreObjPropIRI (c.role r).1
  let rulesCore := p.rules.all fun rs => isCoreObjPropIRI rs.1.1 && isCoreObjPropIRI rs.2.1
  let chainsCore := p.chains.all fun ch =>
    isCoreObjPropIRI ch.head && ch.body.all fun r => isCoreObjPropIRI r.1
  let charsCore :=
    p.chars.reflexive.all (fun r => isCoreObjPropIRI r && (t.lookupRole (r, false)).isSome) &&
    p.chars.irreflexive.all (fun r => isCoreObjPropIRI r && (t.lookupRole (r, false)).isSome) &&
    p.chars.asymmetric.all (fun r => isCoreObjPropIRI r && (t.lookupRole (r, false)).isSome) &&
    p.chars.disjoint.all (fun rs =>
      isCoreObjPropIRI rs.1.1 && isCoreObjPropIRI rs.2.1 &&
      (t.lookupRole rs.1).isSome && (t.lookupRole rs.2).isSome)
  let dataCore :=
    p.subData.all (fun rs => isCoreDataPropIRI rs.1 && isCoreDataPropIRI rs.2) &&
    p.disjointData.all (fun rs => isCoreDataPropIRI rs.1 && isCoreDataPropIRI rs.2) &&
    p.funcData.all isCoreDataPropIRI &&
    p.dataRanges.all (fun rd => isCoreDataPropIRI rd.1 && rd.2.isSROIQD)
  let conceptsCore := allRange t.concepts.size fun j =>
    match c.concept j with
    | .lit a _ => isCoreClassIRI a
    | .self r _ => isCoreObjPropIRI r.1 && (t.lookupRole r).isSome
    | .dataSome dp _ | .dataAll dp _ | .dataMin _ dp _ | .dataMax _ dp _ => isCoreDataPropIRI dp
    | .dataValue dp _ _ => isCoreDataPropIRI dp
    | _ => true
  let aboxCore :=
    p.objAssertions.all (fun rab => isCoreObjPropIRI rab.1) &&
    p.negObjAssertions.all (fun rab => isCoreObjPropIRI rab.1 && (t.lookupRole (rab.1, false)).isSome) &&
    p.dataAssertions.all (fun ral => isCoreDataPropIRI ral.1) &&
    p.negDataAssertions.all (fun ral => isCoreDataPropIRI ral.1)
  canonConcepts && canonRoles && keysCore && chainsGe2 && chainsInterned &&
  rolesCore && rulesCore && chainsCore && charsCore && dataCore &&
  conceptsCore && aboxCore

/-! #### 8.3 Certified `SatClosed` checker (O(|active graph|)) -/

/-- Collect `PosSubterm`-reachable concept ids starting from `c.tbox` antecedents. -/
def collectPosSubterms (t : Table) : Nat → List Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, k :: rest, seen =>
    if seen.contains k then collectPosSubterms t fuel rest seen
    else
      let seen' := seen.insert k
      match t.nodes.getD k .top with
      | .conj l r | .disj l r => collectPosSubterms t fuel (l :: r :: rest) seen'
      | .some _ f | .min 1 _ f => collectPosSubterms t fuel (f :: rest) seen'
      | _ => collectPosSubterms t fuel rest seen'

def posSubtermSet (c : CoreTBox p) : Std.HashSet Nat :=
  let roots := c.tbox.toList.map Prod.fst
  collectPosSubterms c.table (roots.length + 2 * c.table.nodes.size + 1) roots {}

/-- The proper parts of the concepts in `posSet`. -/
def innerParts (t : Table) (posSet : Std.HashSet Nat) : Std.HashSet Nat :=
  posSet.fold (init := {}) fun s k => match t.nodes.getD k .top with
    | .conj l r | .disj l r => (s.insert l).insert r
    | .some _ f | .min 1 _ f => s.insert f
    | _ => s

/-- What a node needs that satisfies the existential `k` on role `r`: its label, or what it implies. -/
def existNeeds (toldMap : Std.HashMap Nat (Array Nat)) (inner affSet : Std.HashSet Nat) (r k : Nat) : Array Nat :=
  if inner.contains k || affSet.contains r then #[k] else toldMap.getD k #[k]

def checkPosSetClosed (c : CoreTBox p) (posSet : Std.HashSet Nat) : Bool :=
  c.tbox.all (fun e => posSet.contains e.1) &&
  parAllHashSet posSet fun k =>
    match c.table.nodes.getD k .top with
    | .conj l r | .disj l r => posSet.contains l && posSet.contains r
    | .some _ f | .min 1 _ f => posSet.contains f
    | _ => true

/-- Check that `affSet` contains all roles affected by `p.chains`. -/
def checkAffSetClosed (c : CoreTBox p) (ix : CoreTBox.Index) (affSet : Std.HashSet Nat) : Bool :=
  p.chains.all fun ch =>
    match c.table.lookupRole (ch.head, false) with
    | none => false
    | some h =>
      (ix.superRoles.getD h #[]).all affSet.contains &&
      (ix.superRoles.getD (ix.inverse.getD h h) #[]).all affSet.contains

/-- Check `NonComposedChains p`. -/
def checkNonComposedChains (c : CoreTBox p) (ix : CoreTBox.Index) (affSet : Std.HashSet Nat) : Bool :=
  p.chains.all fun ch =>
    match c.table.lookupRole (ch.head, false) with
    | none => false
    | some h =>
      if ch.body == [(ch.head, false), (ch.head, false)] then
        p.chains.all fun ch' =>
          ch' == ch || match c.table.lookupRole (ch'.head, false) with
          | none => false
          | some h' =>
            !(ix.superRoles.getD h' #[]).contains h &&
            !(ix.superRoles.getD (ix.inverse.getD h' h') #[]).contains h
      else
        ch.body.all fun b => match c.table.lookupRole b with
          | some br => !affSet.contains br
          | none => false

/-- Sub-checker 1: sizes, `nodeOfWf`, `labelInBounds`, `repInLabels`, `topInLabels`, `labelListIff`. -/
def certSizesAndNodes (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  let n := st.rep.size
  let sizesOk :=
    st.labels.size == n && st.labelList.size == n && st.out.size == n &&
    st.inn.size == n && st.loops.size == n && st.clashed.size == n && crit.size == n
  let nodeOfOk := allHashMap st.nodeOf fun k v =>
    decide (v < n) && st.rep.getD v 0 == k
  let topOpt := c.table.lookup .top
  let nodesOk := parAllRangeC n fun v =>
    if !isActive st crit v then true
    else
      let lab := st.labels.getD v {}
      let ll := st.labelList.getD v #[]
      let llSet : Std.HashSet Nat := ll.foldl (fun s j => s.insert j) {}
      let llSub := ll.all fun j => lab.contains j && decide (j < c.table.concepts.size)
      let labSub := allHashSet lab llSet.contains
      let repOk := lab.contains (st.rep.getD v 0)
      let topOk := match topOpt with | some j => lab.contains j | none => true
      llSub && labSub && repOk && topOk
  sizesOk && nodeOfOk && nodesOk

/-- Helper: check `groupTargetEq` in O(|edges|) using a group → target map. -/
def checkGroupTargets (edges : Array WitnessEdge) : Bool :=
  let gmap : Std.HashMap Nat Nat := edges.foldl (init := {}) fun m e => m.insert e.group e.target
  edges.all fun e => gmap[e.group]? == some e.target

/-! #### Hashed membership indices for the sub-checkers -/

/-- All `(key, value)` pairs of a map of arrays, as a hash set (for fast membership checks). -/
def mapArrSet {β : Type} [BEq β] [Hashable β] (m : Std.HashMap Nat (Array β)) :
    Std.HashSet (Nat × β) :=
  m.fold (fun s a arr => arr.foldl (fun s b => s.insert (a, b)) s) {}

/-- The incoming edges of the nodes with more than 16 of them, listed at the node where each edge starts: `(ρ, v)`
    among those of `w` puts `w * nR + ρ` into the list of `v`. Numbers and no hashing: this is one entry per edge. -/
def innBySource (inn : Array (Array (Nat × Nat))) (nR : Nat) : Array (Array Nat) :=
  (List.range inn.size).foldl (fun m w =>
    let a := inn.getD w #[]
    if 16 < a.size then
      a.foldl (fun m p => if p.1 < nR then m.modify p.2 (·.push (w * nR + p.1)) else m) m
    else m) (Array.replicate inn.size #[])

/-- Whether `(ρ, v)` is among the incoming edges of `w`, where `own` is the list of `v` in `innBySource` and `ownSet`
    has the same numbers if there are more than 16. -/
def innHas (own : Array Nat) (ownSet : Std.HashSet Nat) (inn : Array (Array (Nat × Nat))) (nR v w ρ : Nat) : Bool :=
  let a := inn.getD w #[]
  if a.size ≤ 16 then a.contains (ρ, v)
  else decide (ρ < nR) && if own.size ≤ 16 then own.contains (w * nR + ρ) else ownSet.contains (w * nR + ρ)

/-- Sub-checker 2: `outWf`, `groupTargetEq`, `activeOut`. -/
def certEdges (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  let nR := c.table.roles.size
  let bySource := innBySource st.inn nR
  parAllRangeC st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let edges := st.out.getD v #[]
      let own := bySource.getD v #[]
      let ownSet := if own.size ≤ 16 then {} else arrayContainsSetC own
      checkGroupTargets edges &&
      edges.all fun e =>
        isActive st crit e.target &&
        decide (e.role < nR) &&
        decide (e.count ≥ 1) &&
        innHas own ownSet st.inn nR v e.target e.role &&
        (st.labels.getD e.target {}).contains e.filler

/-- Helper: active node has a positive nominal (O(|labelList[v]|) given `labelListIff`). -/
def hasPosNomArr (c : CoreTBox p) (st : State) (v : Nat) : Bool :=
  (st.labelList.getD v #[]).any fun j =>
    decide (j < c.table.concepts.size) &&
    match c.concept j with
    | .nom _ true => true
    | _ => false

/-- Sub-checker 3: loops and role characteristics. -/
def certLoopsAndChars (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) : Bool :=
  let t := c.table
  let hasNonSimple : Bool :=
    p.chars.irreflexive.any (fun r => (t.lookupRole (r, false)).any affSet.contains) ||
    p.chars.asymmetric.any (fun r => (t.lookupRole (r, false)).any affSet.contains) ||
    p.chars.disjoint.any (fun rs =>
      (t.lookupRole rs.1).any affSet.contains || (t.lookupRole rs.2).any affSet.contains) ||
    selfCharAffected c affSet.contains
  let selfRoleIds : Array Nat := Id.run do
    let mut out : Array Nat := #[]
    for k in [0:t.concepts.size] do
      if let .self r _ := c.concept k then
        if let some ρ := t.lookupRole r then out := out.push ρ
    return out
  let selfIdsComplete : Bool := allRange t.concepts.size fun k =>
    match c.concept k with
    | .self r _ => match t.lookupRole r with | some ρ => selfRoleIds.contains ρ | none => true
    | _ => true
  let hasCharPair : Bool := !p.chars.asymmetric.isEmpty || !p.chars.disjoint.isEmpty
  let nomEdgesByPair : Std.HashMap (Nat × Nat) (Array Nat) :=
    if !hasCharPair then {}
    else Id.run do
      let mut m : Std.HashMap (Nat × Nat) (Array Nat) := {}
      for v in [0:st.rep.size] do
        if !isActive st crit v || !hasPosNomArr c st v then continue
        let cv := canonNom c st crit v
        for e in st.out.getD v #[] do
          if hasPosNomArr c st e.target then
            let cw := canonNom c st crit e.target
            m := m.alter (cv, cw) fun old => some ((old.getD #[]).push e.role)
      return m
  let nomPairComplete : Bool :=
    if !hasCharPair then true
    else allRange st.rep.size fun v =>
      if !isActive st crit v || !hasPosNomArr c st v then true
      else
        let cv := canonNom c st crit v
        (st.out.getD v #[]).all fun e =>
          if !hasPosNomArr c st e.target then true
          else
            let cw := canonNom c st crit e.target
            (nomEdgesByPair.getD (cv, cw) #[]).contains e.role
  selfIdsComplete && nomPairComplete &&
  parAllRangeC st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let loops := st.loops.getD v {}
      let edges := st.out.getD v #[]
      let vHasNom := hasPosNomArr c st v
      let loopsOk :=
        allHashSet loops (fun ρ =>
          decide (ρ < t.roles.size) &&
          (ix.superRoles.getD ρ #[]).all loops.contains &&
          loops.contains (ix.inverse.getD ρ ρ)) &&
        p.chars.reflexive.all (fun r => match t.lookupRole (r, false) with | some ρ => loops.contains ρ | none => true) &&
        p.chars.irreflexive.all (fun r => match t.lookupRole (r, false) with | some ρ => !loops.contains ρ | none => true) &&
        p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with | some ρ => !loops.contains ρ | none => true) &&
        p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
          | some a, some b => !(loops.contains a && loops.contains b)
          | _, _ => true)
      let edgesCharOk := edges.all fun e =>
        let sup := ix.superRoles.getD e.role #[]
        let asymOk := p.chars.asymmetric.all fun r =>
          match t.lookupRole (r, false) with
          | some ρ => !(sup.contains ρ && sup.contains (ix.inverse.getD ρ ρ))
          | none => true
        let disjOk := p.chars.disjoint.all fun rs =>
          match t.lookupRole rs.1, t.lookupRole rs.2 with
          | some a, some b =>
            !(sup.contains a && sup.contains b) &&
            !(sup.contains (ix.inverse.getD a a) && sup.contains (ix.inverse.getD b b))
          | _, _ => true
        let nomSelfOk :=
          if !vHasNom || !hasPosNomArr c st e.target ||
             canonNom c st crit v != canonNom c st crit e.target then true
          else
            p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
              | some ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ)
              | none => true) &&
            p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
              | some a, some b =>
                !sup.contains a && !sup.contains b &&
                !sup.contains (ix.inverse.getD a a) && !sup.contains (ix.inverse.getD b b)
              | _, _ => true) &&
            p.chars.irreflexive.all (fun r => match t.lookupRole (r, false) with
              | some ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ)
              | none => true) &&
            selfRoleIds.all (fun ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ))
        let nomPairOk :=
          if !hasCharPair || !hasPosNomArr c st e.target then true
          else
            let ce := canonNom c st crit e.target
            let sameSrcOk := edges.all fun e₂ =>
              if !hasPosNomArr c st e₂.target || canonNom c st crit e₂.target != ce then true
              else
                let s2 := ix.superRoles.getD e₂.role #[]
                p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
                  | some ρ => !(sup.contains ρ && s2.contains (ix.inverse.getD ρ ρ))
                  | none => true) &&
                p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
                  | some a, some b =>
                    !(sup.contains a && s2.contains b) &&
                    !(sup.contains (ix.inverse.getD a a) && s2.contains (ix.inverse.getD b b))
                  | _, _ => true)
            let innBackOk := (st.inn.getD v #[]).all fun (rIn, u) =>
              if !isActive st crit u || !hasPosNomArr c st u || canonNom c st crit u != ce then true
              else
                let sIn := ix.superRoles.getD rIn #[]
                p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
                  | some ρ =>
                    !(sIn.contains ρ && sup.contains ρ) &&
                    !(sIn.contains (ix.inverse.getD ρ ρ) && sup.contains (ix.inverse.getD ρ ρ))
                  | none => true) &&
                p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
                  | some a, some b =>
                    !(sIn.contains a && sup.contains (ix.inverse.getD b b)) &&
                    !(sIn.contains (ix.inverse.getD a a) && sup.contains b) &&
                    !(sIn.contains b && sup.contains (ix.inverse.getD a a)) &&
                    !(sIn.contains (ix.inverse.getD b b) && sup.contains a)
                  | _, _ => true)
            let oppNomOk :=
              if !vHasNom then true
              else
                let cv := canonNom c st crit v
                (nomEdgesByPair.getD (ce, cv) #[]).all fun r₂ =>
                  let s2 := ix.superRoles.getD r₂ #[]
                  p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
                    | some ρ =>
                      !(sup.contains ρ && s2.contains ρ) &&
                      !(sup.contains (ix.inverse.getD ρ ρ) && s2.contains (ix.inverse.getD ρ ρ))
                    | none => true) &&
                  p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
                    | some a, some b =>
                      !(sup.contains a && s2.contains (ix.inverse.getD b b)) &&
                      !(sup.contains (ix.inverse.getD a a) && s2.contains b)
                    | _, _ => true)
            sameSrcOk && innBackOk && oppNomOk
        asymOk && disjOk && nomSelfOk && nomPairOk
      let groupCharOk :=
        if !hasCharPair then true
        else
          let byGrp : Std.HashMap Nat (Array Nat) := Id.run do
            let mut m : Std.HashMap Nat (Array Nat) := {}
            for idx in [0:edges.size] do
              m := mapPush m edges[idx]!.group idx
            return m
          let byGrpOk := allRange edges.size fun idx =>
            if h : idx < edges.size then (byGrp.getD edges[idx].group #[]).contains idx else true
          byGrpOk && allHashMap byGrp fun _ grp =>
            grp.all fun i₁ => grp.all fun i₂ =>
              if i₁ == i₂ then true
              else
                match edges[i₁]?, edges[i₂]? with
                | some e₁, some e₂ =>
                  let s1 := ix.superRoles.getD e₁.role #[]
                  let s2 := ix.superRoles.getD e₂.role #[]
                  p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
                    | some ρ => !(s1.contains ρ && s2.contains (ix.inverse.getD ρ ρ))
                    | none => true) &&
                  p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
                    | some a, some b =>
                      !(s1.contains a && s2.contains b) &&
                      !(s1.contains (ix.inverse.getD a a) && s2.contains (ix.inverse.getD b b))
                    | _, _ => true)
                | _, _ => false
      let nonSimpleOk :=
        if !hasNonSimple then true
        else edges.isEmpty && (st.inn.getD v #[]).isEmpty && loops.isEmpty
      loopsOk && edgesCharOk && groupCharOk && nonSimpleOk

/-- Helper: check a predicate over all `GraphStep`s from node `w`, ensuring role ids are in bounds. -/
def allGraphSteps (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (w : Nat)
    (f : Bool → Nat → Nat → Bool) : Bool :=
  let rsz := c.table.roles.size
  (st.out.getD w #[]).all (fun e => decide (e.role < rsz) && f true e.role e.target) &&
  (st.inn.getD w #[]).all (fun p => decide (p.1 < rsz) && f false (ix.inverse.getD p.1 p.1) p.2) &&
  allHashSet (st.loops.getD w {}) (fun ρ => decide (ρ < rsz) && f false ρ w)

/-- Precomputed nominal-collapse table for active nodes: `canonArr[v] = canonNom v` and
    `members[r]` lists every active `v` with `canonNom v = r`. -/
structure NomCanonTable where
  canonArr : Array Nat
  members : Array (Array Nat)

def buildNomCanonTable (c : CoreTBox p) (st : State) (crit : Array Bool) : NomCanonTable := Id.run do
  let n := st.rep.size
  let mut cArr : Array Nat := Array.range n
  let mut members : Array (Array Nat) := Array.replicate n #[]
  for v in [0:n] do
    if !isActive st crit v then continue
    let r := canonNom c st crit v
    cArr := cArr.set! v r
    members := members.modify r (·.push v)
  return { canonArr := cArr, members }

def checkNomCanonTable (c : CoreTBox p) (st : State) (crit : Array Bool)
    (tbl : NomCanonTable) : Bool :=
  parAllRangeC st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let r := canonNom c st crit v
      tbl.canonArr.getD v v == r &&
      (tbl.members.getD r #[]).contains v

/-- Helper: check a predicate over all `CanonGraphStep`s from canonical node `u`. -/
@[inline] def allCanonGraphSteps (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (tbl : NomCanonTable) (u : Nat) (f : Nat → Nat → Bool) : Bool :=
  allHashSet (st.loops.getD u {}) (fun a => f a u) &&
  (st.out.getD u #[]).all (fun e => !isActive st crit e.target || f e.role (tbl.canonArr.getD e.target e.target)) &&
  (tbl.members.getD u #[]).all (fun w =>
    (st.inn.getD w #[]).all (fun p => f (ix.inverse.getD p.1 p.1) p.2))

/-- Helper: check a predicate over all `CanonRevGraphStep`s from canonical node `u'`. -/
@[inline] def allCanonRevGraphSteps (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (tbl : NomCanonTable) (u' : Nat) (f : Nat → Nat → Bool) : Bool :=
  allHashSet (st.loops.getD u' {}) (fun a => f a u') &&
  (tbl.members.getD u' #[]).all (fun w =>
    (st.inn.getD w #[]).all (fun p => f p.1 p.2)) &&
  (st.out.getD u' #[]).all (fun e =>
    !isActive st crit e.target || f (ix.inverse.getD e.role e.role) (tbl.canonArr.getD e.target e.target))

/-- Untrusted multi-source forward BFS computing reachable canonical `(u, q)` pairs per active
    chain-affected universal `(ρ', g)` over nominal-collapsed graph steps. -/
def buildChainAllVis (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) (auto : RoleAuto) (nomTbl : NomCanonTable) :
    Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := Id.run do
  let t := c.table
  let n := st.rep.size
  let canonOf (u : Nat) : Nat := nomTbl.canonArr.getD u u
  let mut rootsByPair : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for v in [0:n] do
    if !isActive st crit v then continue
    if !hasPosNomArr c st v &&
        (st.out.getD v #[]).isEmpty && (st.inn.getD v #[]).isEmpty && (st.loops.getD v {}).isEmpty then
      continue
    let cv := canonOf v
    for j in st.labelList.getD v #[] do
      if let .all ρ' g := t.nodes.getD j .top then
        if affSet.contains ρ' then
          rootsByPair := rootsByPair.alter (ρ', g) fun o => some ((o.getD #[]).push cv)
  let mut out : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := {}
  for ((ρ', g), roots) in rootsByPair do
    let q0 := auto.init.getD ρ' 0
    let step0 := auto.step.getD q0 {}
    if step0.isEmpty then continue
    let mut vis : Std.HashSet (Nat × Nat) := {}
    let mut queue : Array (Nat × Nat) := #[]
    for cv in roots do
      for e in st.out.getD cv #[] do
        if isActive st crit e.target then
          let cu' := canonOf e.target
          if let some q' := step0[e.role]? then
            if !vis.contains (cu', q') then
              vis := vis.insert (cu', q'); queue := queue.push (cu', q')
      for w in nomTbl.members.getD cv #[] do
        for (ρ_in, u') in st.inn.getD w #[] do
          if isActive st crit u' && canonOf u' == u' then
            let a := ix.inverse.getD ρ_in ρ_in
            if let some q' := step0[a]? then
              if !vis.contains (u', q') then
                vis := vis.insert (u', q'); queue := queue.push (u', q')
      for a in st.loops.getD cv {} do
        if let some q' := step0[a]? then
          if !vis.contains (cv, q') then
            vis := vis.insert (cv, q'); queue := queue.push (cv, q')
    let mut head := 0
    while head < queue.size do
      let (u, q) := queue[head]!
      head := head + 1
      let stepQ := auto.step.getD q {}
      if stepQ.isEmpty then continue
      for e in st.out.getD u #[] do
        if isActive st crit e.target then
          let cu' := canonOf e.target
          if let some q' := stepQ[e.role]? then
            if !vis.contains (cu', q') then
              vis := vis.insert (cu', q'); queue := queue.push (cu', q')
      for w in nomTbl.members.getD u #[] do
        for (ρ_in, u') in st.inn.getD w #[] do
          if isActive st crit u' && canonOf u' == u' then
            let a := ix.inverse.getD ρ_in ρ_in
            if let some q' := stepQ[a]? then
              if !vis.contains (u', q') then
                vis := vis.insert (u', q'); queue := queue.push (u', q')
      for a in st.loops.getD u {} do
        if let some q' := stepQ[a]? then
          if !vis.contains (u, q') then
            vis := vis.insert (u, q'); queue := queue.push (u, q')
    if !vis.isEmpty then
      out := out.insert (ρ', g) vis
  return out

/-- Helper: check `¬ hasPosNom c st w` for any node `w` (even if `w` is not active). -/
def noPosNomHashSet (c : CoreTBox p) (st : State) (w : Nat) : Bool :=
  allHashSet (st.labels.getD w {}) fun j =>
    !(decide (j < c.table.concepts.size) &&
      match c.concept j with
      | .nom _ true => true
      | _ => false)

/-- Helper: check `allChainClosed` obligations for one `(v, ρ', g)` with `ρ' ∈ affSet`. -/
def checkChainAll (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (v ρ' g : Nat) : Bool :=
  let t := c.table
  p.chains.all fun ch =>
    [false, true].all fun b =>
      match t.lookupRole (ch.head, false) with
      | none => false
      | some h =>
        let hb := if b then ix.inverse.getD h h else h
        if !(ix.superRoles.getD hb #[]).contains ρ' then true
        else
          let word := if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body
          match word with
          | r₁ :: r₂ :: rest =>
            match t.lookupRole r₁, t.lookupRole r₂ with
            | some id₁, some id₂ =>
              let isTrans := ch.body == [(ch.head, false), (ch.head, false)]
              allGraphSteps c ix st v fun fwd₁ ρ₁ u₁ =>
                !(ix.superRoles.getD ρ₁ #[]).contains id₁ ||
                (noPosNomHashSet c st u₁ &&
                 allGraphSteps c ix st u₁ fun fwd₂ ρ₂ u₂ =>
                   !(ix.superRoles.getD ρ₂ #[]).contains id₂ ||
                   (!isTrans && rest.isEmpty && !fwd₁ && !fwd₂ && (st.labels.getD u₂ {}).contains g))
            | _, _ => false
          | _ => true

def collectSatMinWitnesses (seen : List Nat) (okEdge : WitnessEdge → Bool) :
    List WitnessEdge → List WitnessEdge
  | [] => []
  | e :: es =>
    if okEdge e && !seen.contains e.group then
      e :: collectSatMinWitnesses (e.group :: seen) okEdge es
    else
      collectSatMinWitnesses seen okEdge es

/-- Successor / self-loop witnessing of `∃ρ.f` at `v` (no predecessor). -/
def someOldB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (v ρ f : Nat) : Bool :=
  ((st.loops.getD v {}).contains ρ && (st.labels.getD v {}).contains f) ||
  (st.out.getD v #[]).any fun e =>
    (ix.superRoles.getD e.role #[]).contains ρ && (st.labels.getD e.target {}).contains f

/-- Successor / self-loop witnessing of `≥ cnt ρ.f` at `v` (`MinOld` with non-nominal groups). -/
def minOldB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (v cnt ρ f : Nat) : Bool :=
  let lab := st.labels.getD v {}
  let edges := st.out.getD v #[]
  (cnt == 1 && (st.loops.getD v {}).contains ρ && lab.contains f) ||
  (cnt == 1 && edges.any fun e =>
    (ix.superRoles.getD e.role #[]).contains ρ && (st.labels.getD e.target {}).contains f) ||
  edges.any (fun e => e.role == ρ && e.filler == f && decide (e.count ≥ cnt)) ||
  decide ((collectSatMinWitnesses [] (fun e =>
    !hasPosNomArr c st e.target &&
    (ix.superRoles.getD e.role #[]).contains ρ &&
    (st.labels.getD e.target {}).contains f) edges.toList).foldl (fun acc e => acc + e.count) 0 ≥ cnt)

/-- Like `collectSatMinWitnesses`, keyed by `key` (used with the canonical nominal node of the
    target, so the kept edges reach pairwise distinct nominal classes). -/
def collectSatMinKeyed (key : WitnessEdge → Nat) (seen : List Nat) (okEdge : WitnessEdge → Bool) :
    List WitnessEdge → List WitnessEdge
  | [] => []
  | e :: es =>
    if okEdge e && !seen.contains (key e) then
      e :: collectSatMinKeyed key (key e :: seen) okEdge es
    else
      collectSatMinKeyed key seen okEdge es

/-- Successor witnessing of `≥ cnt ρ.f` at `v` that also counts nominal targets: non-nominal
    witnesses by distinct edge group (with their counts), plus one per distinct canonical
    nominal node (`MinOld`, last disjunct, with `esNom` non-empty). -/
def minOldNomB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (v cnt ρ f : Nat) : Bool :=
  let edges := (st.out.getD v #[]).toList
  let nonNom := (collectSatMinWitnesses [] (fun e =>
    !hasPosNomArr c st e.target &&
    (ix.superRoles.getD e.role #[]).contains ρ &&
    (st.labels.getD e.target {}).contains f) edges).foldl (fun acc e => acc + e.count) 0
  let nom := (collectSatMinKeyed (fun e => canonNom c st crit e.target) [] (fun e =>
    hasPosNomArr c st e.target &&
    (ix.superRoles.getD e.role #[]).contains ρ &&
    (st.labels.getD e.target {}).contains f) edges).length
  decide (nonNom + nom ≥ cnt)

/-- Executable `PredSome`: `v` has no positive nominal, some active predecessor, and every active
    predecessor carries `f` along a role whose inverse is below `ρ`. Edges of one group reach one element,
    so another edge of the group may have that role. -/
def predSomeB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool) (v ρ f : Nat) : Bool :=
  !hasPosNomArr c st v &&
  (st.inn.getD v #[]).any (fun q => isActive st crit q.2) &&
  (st.inn.getD v #[]).all fun q => !isActive st crit q.2 ||
    ((st.labels.getD q.2 {}).contains f &&
      ((ix.superRoles.getD (ix.inverse.getD q.1 q.1) #[]).contains ρ ||
        (st.out.getD q.2 #[]).all fun e => e.target != v ||
          (st.out.getD q.2 #[]).any fun e' => e'.group == e.group && decide (e.count ≤ e'.count) &&
            (ix.superRoles.getD (ix.inverse.getD e'.role e'.role) #[]).contains ρ))

/-- Executable `PredMin`. -/
def predMinB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool) (v cnt ρ f : Nat) : Bool :=
  predSomeB c ix st crit v ρ f &&
  (decide (cnt ≤ 1) || (st.out.getD v #[]).any fun e =>
    (ix.superRoles.getD e.role #[]).contains ρ && (st.labels.getD e.target {}).contains f &&
    !hasPosNomArr c st e.target && decide (cnt ≤ e.count + 1))

/-- Root condition, executable: every existential label of `v` is witnessed by a self-loop or an
    outgoing edge, so `v` can be the root of the tree unravelling (`rootSomeOk_of_rootOkB`). -/
def rootOkB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool) (v : Nat) : Bool :=
  (st.labelList.getD v #[]).all fun j =>
    match c.table.nodes.getD j .top with
    | .some ρ f => someOldB c ix st v ρ f
    | .min cnt ρ f => cnt == 0 || minOldB c ix st v cnt ρ f || minOldNomB c ix st crit v cnt ρ f
    | _ => true

end Sabrina.OWL2.SatGraph.Verification
