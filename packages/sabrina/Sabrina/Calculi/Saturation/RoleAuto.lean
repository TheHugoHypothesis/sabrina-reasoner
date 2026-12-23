import Sabrina.Frontend.Preprocess.Interned
import Proofs.Frontend.Preprocess.Interned

/-! # Per-Role Regular-Chain Automaton (`RoleAuto`)

    Compiles a regular OWL 2 DL role hierarchy (`p.rules`, `p.chains`) into a
    compact, Moore-minimized deterministic finite automaton per interned role
    (`RoleAuto.build`), and provides a linear-time kernel-verified simulation
    certificate (`certifyRoleAuto`) proving that the automaton accepts every
    role word derivable via subroles, inverses, and arbitrary regular chains
    (transitive, left-recursive, right-recursive, acyclic, and composed).

    The builder itself is untrusted; soundness of the certificate depends only
    on `certifyRoleAuto` (~25 lines of simulation checks), using strictly
    standard Lean core axioms.
-/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned

/-- Packed deterministic finite automaton over interned role IDs (`0 .. roles.size - 1`).
    Each role `ρ` has initial state `init[ρ] < numStates`. -/
structure RoleAuto where
  numStates : Nat
  /-- Initial state for each interned role ID `ρ < c.table.roles.size`. -/
  init : Array Nat
  /-- Whether state `q` is accepting (matches the empty suffix `ε`). -/
  nullable : Array Bool
  /-- Deterministic transitions `step[q][a]? = some q'` on raw role ID `a`. -/
  step : Array (Std.HashMap Nat Nat)
  /-- Same transitions stored as a flat array for fast iteration. -/
  stepList : Array (Array (Nat × Nat))

/-- Acceptance of a word of interned role IDs from state `q` in `auto`. -/
inductive AutoWord (auto : RoleAuto) : Nat → List Nat → Prop where
  | nil {q : Nat} :
      auto.nullable.getD q false = true →
      AutoWord auto q []
  | cons {q a q' : Nat} {w : List Nat} :
      (auto.step.getD q {})[a]? = some q' →
      AutoWord auto q' w →
      AutoWord auto q (a :: w)

/-! ### 1. Untrusted Builder: Rank-Ordered Thompson NFA → Subset DFA → Moore Minimization -/

structure LocalDFA where
  numStates : Nat
  nullable : Array Bool
  trans : Array (Array (Nat × Nat))

/-- Tag describing the semantic meaning of each state in a per-role Thompson NFA,
    used by `certifyRoleAutoSound` to verify `L(auto, init[r]) ⊆ Sem(r)`. -/
inductive NfaTag where
  | start
  | accept
  | suffix (rem : List Nat) (dst : Nat)
  | splice (roleB : Nat) (qB : Nat) (dst : Nat)
  deriving DecidableEq, Inhabited

/-- Local NFA witness for a complex (chain-affected) role. -/
structure LocalNfaCert where
  numStates : Nat
  tags : Array NfaTag
  eps : Array (Array Nat)
  trans : Array (Array (Nat × Nat))
  deriving Inhabited

/-- Unminimized subset-construction DFA together with its NFA state subsets. -/
structure SubsetDfaCert where
  dfa : RoleAuto
  sets : Array (Array Nat)

/-- Per-role soundness witness: either a simple 2-state subrole DFA or a full NFA+subset witness. -/
inductive LocalSoundCert where
  | simple
  | complex (nfa : LocalNfaCert) (dfa0 : SubsetDfaCert)
  deriving Inhabited

/-- Untrusted soundness witness produced alongside `RoleAuto` by `RoleAuto.buildWithWitness`. -/
structure RoleAutoSoundWitness where
  order : Array Nat
  rankOf : Array Nat
  certs : Array LocalSoundCert
  deriving Inhabited

def minimizeLocalDFA (n : Nat) (nullArr : Array Bool)
    (transArr : Array (Array (Nat × Nat))) : LocalDFA := Id.run do
  if n == 0 then return { numStates := 0, nullable := #[], trans := #[] }
  let mut cls : Array Nat := nullArr.map fun b => if b then 1 else 0
  let mut numCls : Nat := if nullArr.any id && nullArr.any (!·) then 2 else 1
  for _ in [0:n] do
    let mut sigMap : Std.HashMap (Nat × List (Nat × Nat)) Nat := {}
    let mut nextCls : Array Nat := Array.replicate n 0
    let mut nextNum : Nat := 0
    for q in [0:n] do
      let pairs := (transArr.getD q #[]).toList.map fun (a, q2) => (a, cls.getD q2 0)
      let sorted := pairs.mergeSort fun x y => x.1 ≤ y.1
      let sig := (cls.getD q 0, sorted)
      match sigMap[sig]? with
      | some id => nextCls := nextCls.set! q id
      | none =>
        sigMap := sigMap.insert sig nextNum
        nextCls := nextCls.set! q nextNum
        nextNum := nextNum + 1
    if nextNum == numCls then break
    cls := nextCls
    numCls := nextNum
  -- Remap so state 0's class becomes state 0.
  let startCls := cls.getD 0 0
  let mut remap : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert startCls 0
  let mut mNum : Nat := 1
  for q in [0:n] do
    let c := cls.getD q 0
    if !remap.contains c then
      remap := remap.insert c mNum
      mNum := mNum + 1
  let mut mNull : Array Bool := Array.replicate mNum false
  let mut mTrans : Array (Array (Nat × Nat)) := Array.replicate mNum #[]
  let mut filled : Array Bool := Array.replicate mNum false
  for q in [0:n] do
    let rq := remap.getD (cls.getD q 0) 0
    if nullArr.getD q false then mNull := mNull.set! rq true
    if !filled.getD rq false then
      filled := filled.set! rq true
      let pairs := (transArr.getD q #[]).map fun (a, q2) => (a, remap.getD (cls.getD q2 0) 0)
      mTrans := mTrans.set! rq pairs
  return { numStates := mNum, nullable := mNull, trans := mTrans }

private def spliceLocalDFA (roleB : Nat) (dfa : LocalDFA) (src dst : Nat)
    (tags : Array NfaTag) (eps : Array (Array Nat)) (trans : Array (Array (Nat × Nat))) :
    Array NfaTag × Array (Array Nat) × Array (Array (Nat × Nat)) := Id.run do
  let base := eps.size
  let mut tags := tags
  let mut eps := eps
  let mut trans := trans
  for q in [0:dfa.numStates] do
    tags := tags.push (.splice roleB q dst)
    eps := eps.push #[]
    trans := trans.push #[]
  if dfa.numStates > 0 then
    eps := eps.modify src (·.push base)
  for q in [0:dfa.numStates] do
    let mq := base + q
    if dfa.nullable.getD q false then
      eps := eps.modify mq (·.push dst)
    for (a, q2) in dfa.trans.getD q #[] do
      trans := trans.modify mq (·.push (a, base + q2))
  return (tags, eps, trans)

private def epsClose (eps : Array (Array Nat)) (seeds : Array Nat) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut stk : Array Nat := #[]
  for s in seeds do
    if !seen.contains s then
      seen := seen.insert s
      stk := stk.push s
  while !stk.isEmpty do
    let u := stk.back!
    stk := stk.pop
    for v in eps.getD u #[] do
      if !seen.contains v then
        seen := seen.insert v
        stk := stk.push v
  return (seen.toList.mergeSort (· ≤ ·)).toArray

private def determinizeAndMinimize (eps : Array (Array Nat))
    (trans : Array (Array (Nat × Nat))) (startNode acceptNode : Nat)
    (maxStates : Nat := 2048) : Option (LocalDFA × SubsetDfaCert) := Id.run do
  let initSet := epsClose eps #[startNode]
  let mut idOf : Std.HashMap (List Nat) Nat := ({} : Std.HashMap (List Nat) Nat).insert initSet.toList 0
  let mut sets : Array (Array Nat) := #[initSet]
  let mut nullArr : Array Bool := #[]
  let mut dTrans : Array (Array (Nat × Nat)) := #[]
  let mut head : Nat := 0
  while head < sets.size do
    if sets.size > maxStates then return none
    let cur := sets[head]!
    head := head + 1
    nullArr := nullArr.push (cur.contains acceptNode)
    let mut byLetter : Std.HashMap Nat (Array Nat) := {}
    for u in cur do
      for (a, v) in trans.getD u #[] do
        byLetter := byLetter.alter a (fun old => some ((old.getD #[]).push v))
    let mut row : Array (Nat × Nat) := #[]
    for (a, vs) in byLetter do
      let nxt := epsClose eps vs
      let nxtKey := nxt.toList
      let nid ← match idOf[nxtKey]? with
        | some id => pure id
        | none =>
          let id := sets.size
          if id ≥ maxStates then return none
          idOf := idOf.insert nxtKey id
          sets := sets.push nxt
          pure id
      row := row.push (a, nid)
    dTrans := dTrans.push row
  let mut dStep : Array (Std.HashMap Nat Nat) := #[]
  for row in dTrans do
    let mut m : Std.HashMap Nat Nat := {}
    for (a, q2) in row do
      m := m.insert a q2
    dStep := dStep.push m
  let subCert : SubsetDfaCert := {
    dfa := { numStates := sets.size, init := #[0], nullable := nullArr, step := dStep, stepList := dTrans }
    sets
  }
  return some (minimizeLocalDFA sets.size nullArr dTrans, subCert)

/-- Build a Moore-minimized per-role DFA and soundness witness for a regular role hierarchy.
    Returns `none` if the role hierarchy is non-regular or exceeds the state cap. -/
def RoleAuto.buildWithWitness {p : Problem} (c : CoreTBox p) (ix : CoreTBox.Index) :
    Option (RoleAuto × RoleAutoSoundWitness) := Id.run do
  let t := c.table
  let nRoles := t.roles.size
  if nRoles == 0 then
    return some ({ numStates := 0, init := #[], nullable := #[], step := #[], stepList := #[] },
      { order := #[], rankOf := #[], certs := #[] })
  -- Subroles table: `sub[r]` = all `a` with `r ∈ ix.superRoles[a]`.
  let mut sub : Array (Array Nat) := Array.replicate nRoles #[]
  let mut subSet : Array (Std.HashSet Nat) := Array.replicate nRoles {}
  for a in [0:nRoles] do
    for r in ix.superRoles.getD a #[] do
      if r < nRoles && !(subSet.getD r {}).contains a then
        sub := sub.modify r (·.push a)
        subSet := subSet.modify r (·.insert a)
  let isSame (a b : Nat) : Bool :=
    (subSet.getD a {}).contains b && (subSet.getD b {}).contains a
  -- Collect base-name dependencies and run Bellman-Ford to compute role ranks.
  let mut baseIdx : Std.HashMap String Nat := {}
  let mut roleBase : Array Nat := Array.replicate nRoles 0
  for r in [0:nRoles] do
    let bn := (t.roles.getD r ("", false)).1
    let id ← match baseIdx[bn]? with
      | some id => pure id
      | none =>
        let id := baseIdx.size
        baseIdx := baseIdx.insert bn id
        pure id
    roleBase := roleBase.set! r id
  let nBase := baseIdx.size
  let mut weak : Array (Nat × Nat) := #[]
  for a in [0:nRoles] do
    let ba := roleBase.getD a 0
    for r in ix.superRoles.getD a #[] do
      let br := roleBase.getD r 0
      if ba != br then weak := weak.push (ba, br)
  let mut normChains : Array (Array Nat × Nat) := #[]
  let mut strict : Array (Nat × Nat) := #[]
  for ch in p.chains do
    let some h := t.lookupRole (ch.head, false) | return none
    let some wordList := ch.body.mapM (t.lookupRole ·) | return none
    if wordList.length < 2 then return none
    let word := wordList.toArray
    let hInv := ix.inverse.getD h h
    let conv := (wordList.reverse.map fun r => ix.inverse.getD r r).toArray
    normChains := normChains.push (word, h)
    normChains := normChains.push (conv, hInv)
    let bh := roleBase.getD h 0
    if word.size == 2 && isSame word[0]! h && isSame word[1]! h then
      pure ()
    else if isSame word[0]! h then
      for i in [1:word.size] do
        strict := strict.push (roleBase.getD word[i]! 0, bh)
    else if isSame word[word.size - 1]! h then
      for i in [0:word.size - 1] do
        strict := strict.push (roleBase.getD word[i]! 0, bh)
    else
      for r in word do
        strict := strict.push (roleBase.getD r 0, bh)
  let mut rank : Array Nat := Array.replicate nBase 0
  let mut acyclic := false
  for _ in [0:nBase + 1] do
    let mut changed := false
    for (a, b) in weak do
      if rank.getD b 0 < rank.getD a 0 then
        rank := rank.set! b (rank.getD a 0)
        changed := true
    for (a, b) in strict do
      if rank.getD b 0 ≤ rank.getD a 0 then
        rank := rank.set! b (rank.getD a 0 + 1)
        changed := true
    if !changed then
      acyclic := true
      break
  if !acyclic then return none
  -- Sort roles by `(rank, sub.size, roleId)`.
  let order := (Array.range nRoles).qsort fun a b =>
    let ra := rank.getD (roleBase.getD a 0) 0
    let rb := rank.getD (roleBase.getD b 0) 0
    if ra != rb then ra < rb
    else
      let sa := (sub.getD a #[]).size
      let sb := (sub.getD b #[]).size
      if sa != sb then sa < sb else a < b
  let mut rankOf : Array Nat := Array.replicate nRoles 0
  for k in [0:order.size] do
    rankOf := rankOf.set! order[k]! k
  let mut dfas : Array (Option LocalDFA) := Array.replicate nRoles none
  let mut certs : Array LocalSoundCert := Array.replicate nRoles .simple
  for r in order do
    -- Fast path for roles with no chains below them: 2-state DFA directly.
    let mut hasChain := false
    for (_, h) in normChains do
      if (subSet.getD r {}).contains h then
        hasChain := true
        break
    if !hasChain then
      let subs := sub.getD r #[]
      let row := subs.map fun a => (a, 1)
      dfas := dfas.set! r (some { numStates := 2, nullable := #[false, true], trans := #[row, #[]] })
      certs := certs.set! r .simple
      continue
    let mut tags : Array NfaTag := #[.start, .accept]
    let mut eps : Array (Array Nat) := #[#[], #[]]
    let mut trans : Array (Array (Nat × Nat)) := #[#[], #[]]
    -- 1. Direct subroles as single-letter transitions `0 →[a] 1`.
    for a in sub.getD r #[] do
      trans := trans.modify 0 (·.push (a, 1))
    -- 2. Strictly smaller complex (chain-affected) subroles' DFAs.
    --    Simple subroles only accept single subroles of `r`, already added in step 1.
    for s in sub.getD r #[] do
      if !isSame s r then
        if let .complex .. := certs.getD s .simple then
          if let some dfaS := dfas.getD s none then
            (tags, eps, trans) := spliceLocalDFA s dfaS 0 1 tags eps trans
    -- 3. Chains whose head is equivalent to `r`.
    for (word, h) in normChains do
      if isSame h r then
        if word.size == 2 && isSame word[0]! r && isSame word[1]! r then
          eps := eps.modify 1 (·.push 0)
        else if isSame word[0]! r then
          -- Left-recursive: `1 →ε→ j1` with tag `.suffix (word[1..]) 1`, then splice to `1`.
          let rem0 := word.toList.drop 1
          let j1 := eps.size
          tags := tags.push (.suffix rem0 1)
          eps := eps.push #[]
          trans := trans.push #[]
          eps := eps.modify 1 (·.push j1)
          let mut cur := j1
          for i in [1:word.size] do
            let nxt ← if i + 1 == word.size then pure 1
              else
                let id := eps.size
                tags := tags.push (.suffix (word.toList.drop (i + 1)) 1)
                eps := eps.push #[]
                trans := trans.push #[]
                pure id
            let some dfaB := dfas.getD word[i]! none | return none
            (tags, eps, trans) := spliceLocalDFA word[i]! dfaB cur nxt tags eps trans
            cur := nxt
        else if isSame word[word.size - 1]! r then
          -- Right-recursive: `0 →ε→ j0` with tag `.suffix (word[0..m-2]) 0`, then splice to `0`.
          let initList := word.toList.take (word.size - 1)
          let j0 := eps.size
          tags := tags.push (.suffix initList 0)
          eps := eps.push #[]
          trans := trans.push #[]
          eps := eps.modify 0 (·.push j0)
          let mut cur := j0
          for i in [0:word.size - 1] do
            let nxt ← if i + 2 == word.size then pure 0
              else
                let id := eps.size
                tags := tags.push (.suffix (initList.drop (i + 1)) 0)
                eps := eps.push #[]
                trans := trans.push #[]
                pure id
            let some dfaB := dfas.getD word[i]! none | return none
            (tags, eps, trans) := spliceLocalDFA word[i]! dfaB cur nxt tags eps trans
            cur := nxt
        else
          -- Plain acyclic: `0 →ε→ j0` with tag `.suffix word 1`, then splice to `1`.
          let wList := word.toList
          let j0 := eps.size
          tags := tags.push (.suffix wList 1)
          eps := eps.push #[]
          trans := trans.push #[]
          eps := eps.modify 0 (·.push j0)
          let mut cur := j0
          for i in [0:word.size] do
            let nxt ← if i + 1 == word.size then pure 1
              else
                let id := eps.size
                tags := tags.push (.suffix (wList.drop (i + 1)) 1)
                eps := eps.push #[]
                trans := trans.push #[]
                pure id
            let some dfaB := dfas.getD word[i]! none | return none
            (tags, eps, trans) := spliceLocalDFA word[i]! dfaB cur nxt tags eps trans
            cur := nxt
    let some (dfaR, subCert) := determinizeAndMinimize eps trans 0 1 | return none
    dfas := dfas.set! r (some dfaR)
    certs := certs.set! r (.complex { numStates := eps.size, tags, eps, trans } subCert)
  -- Pack all per-role DFAs into one flat `RoleAuto` with disjoint state IDs per role so
  -- reverse path-fact propagation stays scoped to the originating role's automaton.
  let mut init : Array Nat := Array.replicate nRoles 0
  let mut nullable : Array Bool := #[]
  let mut step : Array (Std.HashMap Nat Nat) := #[]
  let mut stepList : Array (Array (Nat × Nat)) := #[]
  for r in [0:nRoles] do
    let some dfaR := dfas.getD r none | return none
    let base := nullable.size
    init := init.set! r base
    for q in [0:dfaR.numStates] do
      nullable := nullable.push (dfaR.nullable.getD q false)
      let rawRow := dfaR.trans.getD q #[]
      let mut m : Std.HashMap Nat Nat := {}
      let mut row : Array (Nat × Nat) := Array.mkEmpty rawRow.size
      for (a, q2) in rawRow do
        let g2 := base + q2
        m := m.insert a g2
        row := row.push (a, g2)
      step := step.push m
      stepList := stepList.push row
  -- Shift spliced `qB` indices in witness tags to global `auto` state IDs.
  let shiftedCerts := certs.map fun
    | .simple => .simple
    | .complex nfa dfa0 =>
      let tags' := nfa.tags.map fun
        | .splice roleB qB dst => .splice roleB (init.getD roleB 0 + qB) dst
        | other => other
      .complex { nfa with tags := tags' } dfa0
  return some ({ numStates := nullable.size, init, nullable, step, stepList },
    { order, rankOf, certs := shiftedCerts })

/-- Build a Moore-minimized per-role DFA for a regular role hierarchy.
    Returns `none` if the role hierarchy is non-regular or exceeds the state cap. -/
def RoleAuto.build {p : Problem} (c : CoreTBox p) (ix : CoreTBox.Index) : Option RoleAuto :=
  (RoleAuto.buildWithWitness c ix).map Prod.fst

/-! ### 2. Kernel-Verified Completeness Certificate (`certifyRoleAuto`) -/

def allRangeRA (n : Nat) (f : Nat → Bool) : Bool :=
  let rec go (i : Nat) : Bool :=
    if i < n then if f i then go (i + 1) else false else true
  termination_by n - i
  go 0

/-- Compute the reachable pair closure starting from `(q1, q2)` via bounded BFS. -/
def collectSubSim (auto : RoleAuto) (q1 q2 : Nat) : Std.HashSet (Nat × Nat) := Id.run do
  let limit := auto.numStates * auto.numStates + 1
  let mut vis : Std.HashSet (Nat × Nat) := ({} : Std.HashSet (Nat × Nat)).insert (q1, q2)
  let mut queue : Array (Nat × Nat) := #[(q1, q2)]
  let mut head : Nat := 0
  let mut steps : Nat := 0
  while head < queue.size && steps < limit do
    steps := steps + 1
    let (u, v) := queue[head]!
    head := head + 1
    for (a, u') in auto.stepList.getD u #[] do
      if let some v' := (auto.step.getD v {})[a]? then
        if !vis.contains (u', v') then
          vis := vis.insert (u', v')
          queue := queue.push (u', v')
  return vis

/-- Decidable check that `L(q1) ⊆ L(q2)` witnessed by a closed pair simulation `vis`. -/
def checkSubSim (auto : RoleAuto) (q1 q2 : Nat) : Bool :=
  let vis := collectSubSim auto q1 q2
  vis.contains (q1, q2) &&
  vis.toList.all fun (u, v) =>
    (!auto.nullable.getD u false || auto.nullable.getD v false) &&
    (auto.stepList.getD u #[]).all fun (a, u') =>
      match (auto.step.getD v {})[a]? with
      | some v' => vis.contains (u', v')
      | none => false

/-- Compute the reachable product closure for chain `body ⊑ head` via bounded BFS. -/
def collectChainSim (auto : RoleAuto) (body : Array Nat) (hInit : Nat) :
    Std.HashSet (Nat × Nat × Nat) := Id.run do
  if body.isEmpty then return {}
  let s0 := auto.init.getD body[0]! 0
  let limit := (body.size + 1) * auto.numStates * auto.numStates + 1
  let mut vis : Std.HashSet (Nat × Nat × Nat) :=
    ({} : Std.HashSet (Nat × Nat × Nat)).insert (0, s0, hInit)
  let mut queue : Array (Nat × Nat × Nat) := #[(0, s0, hInit)]
  let mut head : Nat := 0
  let mut steps : Nat := 0
  while head < queue.size && steps < limit do
    steps := steps + 1
    let (i, qc, qt) := queue[head]!
    head := head + 1
    if auto.nullable.getD qc false && i + 1 < body.size then
      let nxt := (i + 1, auto.init.getD body[i + 1]! 0, qt)
      if !vis.contains nxt then
        vis := vis.insert nxt
        queue := queue.push nxt
    for (a, qc') in auto.stepList.getD qc #[] do
      if let some qt' := (auto.step.getD qt {})[a]? then
        let nxt := (i, qc', qt')
        if !vis.contains nxt then
          vis := vis.insert nxt
          queue := queue.push nxt
  return vis

/-- Decidable check that `L(body[0]) · ... · L(body[m-1]) ⊆ L(hInit)` via closed simulation `vis`. -/
def checkChainSim (auto : RoleAuto) (body : Array Nat) (hInit : Nat) : Bool :=
  if h : 0 < body.size then
    let s0 := auto.init.getD body[0] 0
    let vis := collectChainSim auto body hInit
    vis.contains (0, s0, hInit) &&
    vis.toList.all fun (i, qc, qt) =>
      (!auto.nullable.getD qc false ||
        if i + 1 < body.size then
          vis.contains (i + 1, auto.init.getD body[i + 1]! 0, qt)
        else
          auto.nullable.getD qt false) &&
      (auto.stepList.getD qc #[]).all fun (a, qc') =>
        match (auto.step.getD qt {})[a]? with
        | some qt' => vis.contains (i, qc', qt')
        | none => false
  else false

/-- Check structural consistency between `auto.step` and `auto.stepList`. -/
def checkAutoWf (c : CoreTBox p) (auto : RoleAuto) : Bool :=
  auto.init.size == c.table.roles.size &&
  auto.nullable.size == auto.numStates &&
  auto.step.size == auto.numStates &&
  auto.stepList.size == auto.numStates &&
  allRangeRA c.table.roles.size (fun r => auto.init.getD r 0 < auto.numStates) &&
  allRangeRA auto.numStates fun q =>
    let m := auto.step.getD q {}
    let arr := auto.stepList.getD q #[]
    let mOk :=
      if arr.size ≤ 16 then
        m.toList.all (fun (a, q') => arr.contains (a, q') && q' < auto.numStates)
      else
        let arrSet : Std.HashSet (Nat × Nat) := arr.foldl (fun s p => s.insert p) {}
        m.toList.all (fun (a, q') => arrSet.contains (a, q') && q' < auto.numStates)
    mOk &&
    arr.all (fun (a, q') => m[a]? == some q' && q' < auto.numStates)

/-- Kernel-verifiable completeness certificate for `RoleAuto` against `p.rules` and `p.chains`. -/
def certifyRoleAuto {p : Problem} (c : CoreTBox p) (auto : RoleAuto) : Bool :=
  let t := c.table
  let ix := c.index
  checkAutoWf c auto &&
  -- 1. Single-letter acceptance: every interned role `a` accepts `[a]`.
  allRangeRA t.roles.size (fun a =>
    match (auto.step.getD (auto.init.getD a 0) {})[a]? with
    | some q' => auto.nullable.getD q' false
    | none => false) &&
  -- 2. Subroles (both directions of `p.rules` and their converses).
  p.rules.all (fun (r, s) =>
    match t.lookupRole r, t.lookupRole s with
    | some ir, some is_ =>
      checkSubSim auto (auto.init.getD ir 0) (auto.init.getD is_ 0) &&
      checkSubSim auto (auto.init.getD (ix.inverse.getD ir ir) 0) (auto.init.getD (ix.inverse.getD is_ is_) 0)
    | _, _ => false) &&
  -- 3. Chains (forward `ch.body ⊑ ch.head` and converse `flipWord ch.body ⊑ ch.head⁻`).
  p.chains.all fun ch =>
    match t.lookupRole (ch.head, false), ch.body.mapM (t.lookupRole ·) with
    | some ih, some ws =>
      let ihInv := ix.inverse.getD ih ih
      let conv := ws.reverse.map fun r => ix.inverse.getD r r
      checkChainSim auto ws.toArray (auto.init.getD ih 0) &&
      checkChainSim auto conv.toArray (auto.init.getD ihInv 0)
    | _, _ => false

/-! ### 3. Soundness Proofs of `certifyRoleAuto` -/

/-- Well-formedness properties extracted from `checkAutoWf`. -/
structure AutoWf (c : CoreTBox p) (auto : RoleAuto) : Prop where
  initSize : auto.init.size = c.table.roles.size
  initLt : ∀ r, r < c.table.roles.size → auto.init.getD r 0 < auto.numStates
  stepMemList : ∀ q, q < auto.numStates → ∀ a q',
    (auto.step.getD q {})[a]? = some q' →
    (a, q') ∈ (auto.stepList.getD q #[]).toList ∧ q' < auto.numStates
  listMemStep : ∀ q, q < auto.numStates → ∀ a q',
    (a, q') ∈ (auto.stepList.getD q #[]).toList →
    (auto.step.getD q {})[a]? = some q' ∧ q' < auto.numStates

/-- Certified properties extracted from `certifyRoleAuto c auto = true`. -/
structure RoleAutoCert (c : CoreTBox p) (auto : RoleAuto) : Prop where
  wf : AutoWf c auto
  single : ∀ a, a < c.table.roles.size → AutoWord auto (auto.init.getD a 0) [a]
  sub : ∀ rs ∈ p.rules, ∀ ir is_,
    c.table.lookupRole rs.1 = some ir → c.table.lookupRole rs.2 = some is_ →
    (∀ w, AutoWord auto (auto.init.getD ir 0) w → AutoWord auto (auto.init.getD is_ 0) w) ∧
    (∀ w, AutoWord auto (auto.init.getD (c.index.inverse.getD ir ir) 0) w →
          AutoWord auto (auto.init.getD (c.index.inverse.getD is_ is_) 0) w)
  chainFwd : ∀ ch ∈ p.chains, ∀ ih ws,
    c.table.lookupRole (ch.head, false) = some ih →
    ch.body.mapM (c.table.lookupRole ·) = some ws →
    ∀ (us : List (List Nat)), us.length = ws.length →
      (∀ k (hk : k < us.length),
        AutoWord auto (auto.init.getD (ws.toArray.getD k 0) 0) us[k]) →
      AutoWord auto (auto.init.getD ih 0) us.flatten
  chainRev : ∀ ch ∈ p.chains, ∀ ih ws,
    c.table.lookupRole (ch.head, false) = some ih →
    ch.body.mapM (c.table.lookupRole ·) = some ws →
    ∀ (us : List (List Nat)),
      us.length = (ws.reverse.map fun r => c.index.inverse.getD r r).length →
      (∀ k (hk : k < us.length),
        AutoWord auto (auto.init.getD ((ws.reverse.map fun r => c.index.inverse.getD r r).toArray.getD k 0) 0) us[k]) →
      AutoWord auto (auto.init.getD (c.index.inverse.getD ih ih) 0) us.flatten

/-! ### 4. Kernel-Verified Soundness Certificate (`certifyRoleAutoSound`) -/

/-- Semantic soundness of `RoleAuto`: every word accepted from `auto.init[r]` entails
    `c.role r` in every model of `p`. -/
def RoleAutoSound {p : Problem} (c : CoreTBox p) (auto : RoleAuto) : Prop :=
  ∀ {dm : DatatypeMap} (i : Interpretation dm), p.Models i →
  ∀ r, r < c.table.roles.size →
  ∀ w, AutoWord auto (auto.init.getD r 0) w →
  ∀ x y, objPath i (w.map c.role) x y → holdsOriented i (c.role r) x y

/-- Structural well-formedness check for a standalone `RoleAuto` (without role `init` table). -/
def checkDfaWf (dfa : RoleAuto) : Bool :=
  dfa.nullable.size == dfa.numStates &&
  dfa.step.size == dfa.numStates &&
  dfa.stepList.size == dfa.numStates &&
  allRangeRA dfa.numStates fun q =>
    let m := dfa.step.getD q {}
    let arr := dfa.stepList.getD q #[]
    m.toList.all (fun (a, q') => arr.contains (a, q') && q' < dfa.numStates) &&
    arr.all (fun (a, q') => m[a]? == some q' && q' < dfa.numStates)

structure DfaWf (dfa : RoleAuto) : Prop where
  stepMemList : ∀ q, q < dfa.numStates → ∀ a q',
    (dfa.step.getD q {})[a]? = some q' →
    (a, q') ∈ (dfa.stepList.getD q #[]).toList ∧ q' < dfa.numStates
  listMemStep : ∀ q, q < dfa.numStates → ∀ a q',
    (a, q') ∈ (dfa.stepList.getD q #[]).toList →
    (dfa.step.getD q {})[a]? = some q' ∧ q' < dfa.numStates

/-- Cross-automaton simulation BFS: reachable pairs `(u, v)` from `(q1, q2)` with `u ∈ a1`, `v ∈ a2`. -/
def collectSubSimCross (a1 a2 : RoleAuto) (q1 q2 : Nat) : Std.HashSet (Nat × Nat) := Id.run do
  let limit := a1.numStates * a2.numStates + 1
  let mut vis : Std.HashSet (Nat × Nat) := ({} : Std.HashSet (Nat × Nat)).insert (q1, q2)
  let mut queue : Array (Nat × Nat) := #[(q1, q2)]
  let mut head : Nat := 0
  let mut steps : Nat := 0
  while head < queue.size && steps < limit do
    steps := steps + 1
    let (u, v) := queue[head]!
    head := head + 1
    for (a, u') in a1.stepList.getD u #[] do
      if let some v' := (a2.step.getD v {})[a]? then
        if !vis.contains (u', v') then
          vis := vis.insert (u', v')
          queue := queue.push (u', v')
  return vis

/-- Decidable check that `L(a1, q1) ⊆ L(a2, q2)`. -/
def checkSubSimCross (a1 a2 : RoleAuto) (q1 q2 : Nat) : Bool :=
  let vis := collectSubSimCross a1 a2 q1 q2
  vis.contains (q1, q2) &&
  vis.toList.all fun (u, v) =>
    (!a1.nullable.getD u false || a2.nullable.getD v false) &&
    (a1.stepList.getD u #[]).all fun (a, u') =>
      match (a2.step.getD v {})[a]? with
      | some v' => vis.contains (u', v')
      | none => false

/-- Untrusted BFS computing shortest ε-distances and parent pointers from `src`. -/
def computeEpsDist (n : Nat) (eps : Array (Array Nat)) (src : Nat) :
    Array (Option Nat) × Array Nat := Id.run do
  let mut dist : Array (Option Nat) := Array.replicate n none
  let mut parent : Array Nat := Array.replicate n 0
  if src < n then
    dist := dist.set! src (some 0)
    let mut q : Array Nat := #[src]
    let mut head : Nat := 0
    while head < q.size do
      let u := q[head]!
      head := head + 1
      let d := (dist.getD u none).getD 0
      for v in eps.getD u #[] do
        if v < n && (dist.getD v none).isNone then
          dist := dist.set! v (some (d + 1))
          parent := parent.set! v u
          q := q.push v
  return (dist, parent)

/-- Linear-time verifier for `computeEpsDist`: every state with `dist[w] = some d`
    is ε-reachable from `src` in `d` steps. -/
def verifyEpsParent (n : Nat) (eps : Array (Array Nat)) (src : Nat)
    (dist : Array (Option Nat)) (parent : Array Nat) : Bool :=
  dist.size == n && parent.size == n &&
  allRangeRA n fun w =>
    match dist.getD w none with
    | none => true
    | some 0 => w == src
    | some (d + 1) =>
      let u := parent.getD w 0
      u < n && dist.getD u none == some d && (eps.getD u #[]).contains w

def checkChainOne (ix : CoreTBox.Index) (r mode : Nat) (rem : List Nat)
    (h : Nat) (w : List Nat) : Bool :=
  (ix.superRoles.getD h #[]).contains r &&
  match mode with
  | 0 =>
    match w with
    | [b0, b1] => (ix.superRoles.getD r #[]).contains b0 && (ix.superRoles.getD r #[]).contains b1
    | _ => false
  | 1 => w == rem
  | 2 =>
    match w.reverse with
    | bLast :: revInit => revInit.reverse == rem && (ix.superRoles.getD r #[]).contains bLast
    | [] => false
  | 3 =>
    match w with
    | b0 :: rest => rest == rem && (ix.superRoles.getD r #[]).contains b0
    | [] => false
  | _ => false

/-- Check that `p.chains` (forward or converse) justifies a chain-entry ε-transition on role `r`:
    - `mode = 0`: transitivity (`r ∘ r ⊑ r`)
    - `mode = 1`: acyclic (`rem ⊑ r`)
    - `mode = 2`: right-recursive (`rem ++ [r] ⊑ r`)
    - `mode = 3`: left-recursive (`r :: rem ⊑ r`). -/
def checkChainMatches {p : Problem} (c : CoreTBox p) (ix : CoreTBox.Index)
    (r mode : Nat) (rem : List Nat) : Bool :=
  let t := c.table
  p.chains.any fun ch =>
    match t.lookupRole (ch.head, false), ch.body.mapM (t.lookupRole ·) with
    | some ih, some ws =>
      let ihInv := ix.inverse.getD ih ih
      let conv := ws.reverse.map fun x => ix.inverse.getD x x
      checkChainOne ix r mode rem ih ws || checkChainOne ix r mode rem ihInv conv
    | _, _ => false

def isNonSpliceTag : NfaTag → Bool
  | .splice .. => false
  | _ => true

/-- Check one local complex NFA witness against `tags`, `p.chains`, `ix.superRoles`, and `auto`. -/
def checkLocalNfa {p : Problem} (c : CoreTBox p) (ix : CoreTBox.Index)
    (auto : RoleAuto) (rankOf : Array Nat) (k r : Nat) (nfa : LocalNfaCert) : Bool :=
  let n := nfa.numStates
  decide (2 ≤ n) &&
  nfa.tags.size == n && nfa.eps.size == n && nfa.trans.size == n &&
  (nfa.tags.getD 0 .accept == .start) &&
  (nfa.tags.getD 1 .start == .accept) &&
  -- Every `.splice` tag points to a strictly earlier role and a non-splice `dst < n`.
  allRangeRA n (fun u =>
    match nfa.tags.getD u .start with
    | .splice roleB qB dst =>
      decide (roleB < c.table.roles.size) &&
      decide (rankOf.getD roleB k < k) &&
      decide (qB < auto.numStates) &&
      decide (dst < n) &&
      isNonSpliceTag (nfa.tags.getD dst .start)
    | _ => true) &&
  -- Every ε-edge `u -ε-> v` is justified by `tags[u]` and `tags[v]`.
  allRangeRA n (fun u =>
    (nfa.eps.getD u #[]).all fun v =>
      decide (v < n) &&
      match nfa.tags.getD u .start, nfa.tags.getD v .start with
      | .accept, .start => checkChainMatches c ix r 0 []
      | .start, .suffix rem 1 => checkChainMatches c ix r 1 rem
      | .start, .suffix rem 0 => checkChainMatches c ix r 2 rem
      | .accept, .suffix rem 1 => checkChainMatches c ix r 3 rem
      | .start, .splice roleB qB dst =>
        qB == auto.init.getD roleB 0 &&
        (ix.superRoles.getD roleB #[]).contains r &&
        nfa.tags.getD dst .start == .accept
      | .suffix (b :: rest) dst0, .splice roleB qB dst =>
        roleB == b && qB == auto.init.getD roleB 0 &&
        if rest.isEmpty then
          nfa.tags.getD dst .start == (if dst0 == 0 then .start else .accept)
        else
          nfa.tags.getD dst .start == .suffix rest dst0
      | .splice _ qB dst, _ =>
        v == dst && auto.nullable.getD qB false
      | _, _ => false) &&
  -- Every letter edge `u -[a]-> v` is justified by `tags[u]` and `tags[v]`.
  allRangeRA n fun u =>
    (nfa.trans.getD u #[]).all fun (a, v) =>
      decide (v < n) &&
      match nfa.tags.getD u .start, nfa.tags.getD v .start with
      | .start, .accept => (ix.superRoles.getD a #[]).contains r
      | .splice roleB qB dst, .splice roleB' qB' dst' =>
        roleB == roleB' && dst == dst' && (auto.step.getD qB {})[a]? == some qB'
      | _, _ => false

/-- Check subset-construction DFA witness `dfa0` against `nfa`, plus `L(auto, init[r]) ⊆ L(dfa0, 0)`. -/
def checkSubsetDfa (auto : RoleAuto) (r : Nat) (nfa : LocalNfaCert) (dfa0 : SubsetDfaCert) : Bool :=
  let m := dfa0.dfa.numStates
  let n := nfa.numStates
  decide (0 < m) &&
  checkDfaWf dfa0.dfa &&
  dfa0.sets.size == m &&
  -- Precompute and verify BFS ε-reachability for every NFA state `u < n`.
  let epsData := (Array.range n).map fun u => computeEpsDist n nfa.eps u
  allRangeRA n (fun u =>
    let (d, p) := epsData.getD u (#[], #[])
    verifyEpsParent n nfa.eps u d p) &&
  -- Start state `0`: every `v ∈ sets[0]` is ε-reachable from NFA start `0`.
  (dfa0.sets.getD 0 #[]).all (fun v =>
    decide (v < n) && ((epsData.getD 0 (#[], #[])).1.getD v none).isSome) &&
  -- Every subset state `q < m`: nullable contains `1`, and transitions match `nfa.trans` + `eps*`.
  allRangeRA m (fun q =>
    let sq := dfa0.sets.getD q #[]
    let byA : Std.HashMap Nat (Array (Nat × Nat)) := Id.run do
      let mut mA : Std.HashMap Nat (Array (Nat × Nat)) := {}
      for iv in [0:sq.size] do
        let v := sq[iv]!
        if v < n then
          let tr := nfa.trans.getD v #[]
          for it in [0:tr.size] do
            let (a', _) := tr[it]!
            mA := mA.alter a' fun o => some ((o.getD #[]).push (iv, it))
      return mA
    (!dfa0.dfa.nullable.getD q false || sq.contains 1) &&
    (dfa0.dfa.stepList.getD q #[]).all fun (a, q') =>
      let cands := byA.getD a #[]
      (dfa0.sets.getD q' #[]).all fun v' =>
        decide (v' < n) &&
        cands.any fun (iv, it) =>
          if h1 : iv < sq.size then
            let v := sq[iv]
            decide (v < n) &&
            let tr := nfa.trans.getD v #[]
            if h2 : it < tr.size then
              let (a', v1) := tr[it]
              a' == a && decide (v1 < n) && ((epsData.getD v1 (#[], #[])).1.getD v' none).isSome
            else false
          else false) &&
  -- Final minimized DFA at `auto.init[r]` is simulated by `dfa0` at `0`.
  checkSubSimCross auto dfa0.dfa (auto.init.getD r 0) 0

/-- Check simple 2-state subrole DFA directly (fast path for roles with no chains below them). -/
def checkSimpleRole (ix : CoreTBox.Index) (auto : RoleAuto) (r : Nat) : Bool :=
  let q0 := auto.init.getD r 0
  !auto.nullable.getD q0 false &&
  (auto.stepList.getD q0 #[]).all fun (a, q1) =>
    (ix.superRoles.getD a #[]).contains r &&
    (auto.stepList.getD q1 #[]).isEmpty

/-- Kernel-verifiable soundness certificate proving `RoleAutoSound c auto` (every word
    accepted from `auto.init[r]` semantically entails `c.role r`). -/
def certifyRoleAutoSound {p : Problem} (c : CoreTBox p) (ix : CoreTBox.Index)
    (auto : RoleAuto) (wit : RoleAutoSoundWitness) : Bool :=
  let nRoles := c.table.roles.size
  checkAutoWf c auto &&
  wit.order.size == nRoles &&
  wit.rankOf.size == nRoles &&
  wit.certs.size == nRoles &&
  -- `order` and `rankOf` form a bijection on `0 .. nRoles - 1`.
  allRangeRA nRoles (fun k =>
    let r := wit.order.getD k 0
    decide (r < nRoles) && wit.rankOf.getD r nRoles == k) &&
  allRangeRA nRoles (fun r =>
    let k := wit.rankOf.getD r nRoles
    decide (k < nRoles) && wit.order.getD k nRoles == r) &&
  -- Per-role soundness check in rank order.
  allRangeRA nRoles fun k =>
    let r := wit.order.getD k 0
    match wit.certs.getD r .simple with
    | .simple => checkSimpleRole ix auto r
    | .complex nfa dfa0 =>
      checkLocalNfa c ix auto wit.rankOf k r nfa &&
      checkSubsetDfa auto r nfa dfa0

def baseTagSem {p : Problem} (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (r : Nat) : NfaTag → i.Object → i.Object → Prop
  | .start, x, z => holdsOriented i (c.role r) x z
  | .accept, x, z => ∀ w, holdsOriented i (c.role r) w x → holdsOriented i (c.role r) w z
  | .suffix rem dst, x, z =>
      ∃ y, objPath i (rem.map c.role) x y ∧
        (if dst == 0 then holdsOriented i (c.role r) y z
         else ∀ w, holdsOriented i (c.role r) w y → holdsOriented i (c.role r) w z)
  | .splice .., _, _ => False

def nfaTagSem {p : Problem} (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (auto : RoleAuto) (r : Nat) (tags : Array NfaTag) (u : Nat) (x z : i.Object) : Prop :=
  match tags.getD u .start with
  | .splice _ qB dst =>
      ∃ uWord y, AutoWord auto qB uWord ∧ objPath i (uWord.map c.role) x y ∧
        baseTagSem c i r (tags.getD dst .start) y z
  | tag => baseTagSem c i r tag x z

/-- Build and runtime-certify both completeness (`certifyRoleAuto`) and soundness
    (`certifyRoleAutoSound`) of `RoleAuto`. Returns `none` if `p.chains` is empty,
    the role hierarchy is non-regular, or either certificate fails. -/
def buildCertifiedRoleAuto {p : Problem} (c : CoreTBox p) (ix : CoreTBox.Index) :
    Option RoleAuto :=
  if p.chains.isEmpty then none
  else match RoleAuto.buildWithWitness c ix with
  | some (auto, wit) =>
    if certifyRoleAuto c auto && certifyRoleAutoSound c ix auto wit then some auto else none
  | none => none

/-- Roles that may acquire edges through a chain, including converse and super-roles. -/
def chainRoles {p : Problem} (c : CoreTBox p) (ix : CoreTBox.Index) : Std.HashSet Nat := Id.run do
  let mut roles := {}
  for chain in p.chains do
    if let some r := c.table.lookupRole (chain.head, false) then
      for s in (ix.superRoles.getD r #[]) ++ (ix.superRoles.getD (ix.inverse.getD r r) #[]) do
        roles := roles.insert s
  return roles

/-- Reachable automaton states from `start` via bounded BFS on `auto.stepList`. -/
def autoReachableStates (auto : RoleAuto) (start : Nat) : Array Nat := Id.run do
  if start ≥ auto.numStates then return #[]
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert start
  let mut queue : Array Nat := #[start]
  let mut head : Nat := 0
  while head < queue.size do
    let q := queue[head]!
    head := head + 1
    for (_, q') in auto.stepList.getD q #[] do
      if q' < auto.numStates && !seen.contains q' then
        seen := seen.insert q'
        queue := queue.push q'
  return queue

/-- Build reverse transition index `revStepMap[q'][a] = #[q, ...]` for `auto`. -/
def buildAutoRevStepMap (auto : RoleAuto) : Array (Std.HashMap Nat (Array Nat)) := Id.run do
  let mut rev : Array (Std.HashMap Nat (Array Nat)) := Array.replicate auto.numStates {}
  for q in [0:auto.numStates] do
    for (a, q') in auto.stepList.getD q #[] do
      if q' < auto.numStates then
        rev := rev.modify q' fun m => m.alter a fun old => some ((old.getD #[]).push q)
  return rev

end Sabrina.OWL2.SatGraph
