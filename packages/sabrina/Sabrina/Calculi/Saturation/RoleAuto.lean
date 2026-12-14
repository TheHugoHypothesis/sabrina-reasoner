import Sabrina.Frontend.Preprocess.Interned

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

private structure LocalDFA where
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

private def minimizeLocalDFA (n : Nat) (nullArr : Array Bool)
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

private def allRangeRA (n : Nat) (f : Nat → Bool) : Bool :=
  let rec go (i : Nat) : Bool :=
    if i < n then if f i then go (i + 1) else false else true
  termination_by n - i
  go 0

private theorem allRangeRA_iff {n : Nat} {f : Nat → Bool} :
    allRangeRA n f = true ↔ ∀ i, i < n → f i = true := by
  have hgo : ∀ i, allRangeRA.go n f i = true ↔ ∀ j, i ≤ j → j < n → f j = true := by
    intro i
    induction h : n - i generalizing i with
    | zero =>
      have hge : ¬ i < n := by omega
      unfold allRangeRA.go; simp only [hge, ↓reduceIte, true_iff]; intro j _ _; omega
    | succ k ih =>
      have hlt : i < n := by omega
      unfold allRangeRA.go; simp only [hlt, ↓reduceIte]
      cases hfi : f i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
        exact fun hall => by have := hall i (Nat.le_refl _) hlt; rw [hfi] at this; cases this
      | true =>
        simp only [↓reduceIte, ih (i + 1) (by omega)]
        constructor
        · intro hall j hij hj
          rcases Nat.eq_or_lt_of_le hij with rfl | hgt
          · exact hfi
          · exact hall j hgt hj
        · intro hall j hij hj
          exact hall j (by omega) hj
  simpa [allRangeRA] using hgo 0

/-- Compute the reachable pair closure starting from `(q1, q2)` via bounded BFS. -/
private def collectSubSim (auto : RoleAuto) (q1 q2 : Nat) : Std.HashSet (Nat × Nat) := Id.run do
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
private def checkSubSim (auto : RoleAuto) (q1 q2 : Nat) : Bool :=
  let vis := collectSubSim auto q1 q2
  vis.contains (q1, q2) &&
  vis.toList.all fun (u, v) =>
    (!auto.nullable.getD u false || auto.nullable.getD v false) &&
    (auto.stepList.getD u #[]).all fun (a, u') =>
      match (auto.step.getD v {})[a]? with
      | some v' => vis.contains (u', v')
      | none => false

/-- Compute the reachable product closure for chain `body ⊑ head` via bounded BFS. -/
private def collectChainSim (auto : RoleAuto) (body : Array Nat) (hInit : Nat) :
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
private def checkChainSim (auto : RoleAuto) (body : Array Nat) (hInit : Nat) : Bool :=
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
private def checkAutoWf (c : CoreTBox p) (auto : RoleAuto) : Bool :=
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

private theorem contains_foldl_insert_pair (arr : Array (Nat × Nat))
    (init : Std.HashSet (Nat × Nat)) (x : Nat × Nat) :
    (arr.foldl (fun s p => s.insert p) init).contains x = true →
    init.contains x = true ∨ x ∈ arr.toList := by
  rw [← Array.foldl_toList]
  induction arr.toList generalizing init with
  | nil => intro h; exact Or.inl h
  | cons hd tl ih =>
    intro h
    simp only [List.foldl_cons] at h
    rcases ih (init.insert hd) h with h1 | h2
    · rw [Std.HashSet.contains_insert] at h1
      rcases Bool.or_eq_true_iff.mp h1 with hhd | hinit
      · have heq := beq_iff_eq.mp hhd
        subst heq
        exact Or.inr List.mem_cons_self
      · exact Or.inl hinit
    · exact Or.inr (List.mem_cons_of_mem _ h2)

private theorem checkAutoWf_sound {p : Problem} {c : CoreTBox p} {auto : RoleAuto}
    (h : checkAutoWf c auto = true) : AutoWf c auto := by
  unfold checkAutoWf at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hinitS, _⟩, _⟩, _⟩, hinitLt⟩, hqAll⟩ := h
  refine ⟨hinitS, fun r hr => decide_eq_true_iff.mp (allRangeRA_iff.mp hinitLt r hr), ?_, ?_⟩
  · intro q hq a q' hstep
    have hqOk := allRangeRA_iff.mp hqAll q hq
    simp only [Bool.and_eq_true] at hqOk
    have hmem : (a, q') ∈ (auto.step.getD q {}).toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hstep
    have hmOk := hqOk.1
    split at hmOk
    · have h1 := List.all_eq_true.mp hmOk (a, q') hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ⟨Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h1.1), h1.2⟩
    · have h1 := List.all_eq_true.mp hmOk (a, q') hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rcases contains_foldl_insert_pair (auto.stepList.getD q #[]) {} (a, q') h1.1 with hnil | hIn
      · simp at hnil
      · exact ⟨hIn, h1.2⟩
  · intro q hq a q' hmem
    have hqOk := allRangeRA_iff.mp hqAll q hq
    simp only [Bool.and_eq_true] at hqOk
    have h1 := Array.all_eq_true.mp hqOk.2
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    have hidx' : idx < (auto.stepList.getD q #[]).size := hidx
    have h2 := h1 idx hidx'
    have heq' : (auto.stepList.getD q #[])[idx] = (a, q') := heq
    rw [heq'] at h2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    exact h2

private theorem checkSubSim_sound {p : Problem} {c : CoreTBox p} {auto : RoleAuto}
    (hwf : AutoWf c auto) {q1 q2 : Nat} (hq1 : q1 < auto.numStates)
    (hsim : checkSubSim auto q1 q2 = true) :
    ∀ w, AutoWord auto q1 w → AutoWord auto q2 w := by
  unfold checkSubSim at hsim
  simp only [Bool.and_eq_true] at hsim
  obtain ⟨hstart, hall⟩ := hsim
  have hinv : ∀ w u v, u < auto.numStates →
      (collectSubSim auto q1 q2).contains (u, v) = true →
      AutoWord auto u w → AutoWord auto v w := by
    intro w
    induction w with
    | nil =>
      intro u v _ hvis haw
      cases haw with
      | nil hnull =>
        have hmem : (u, v) ∈ (collectSubSim auto q1 q2).toList :=
          Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
        have hrow := List.all_eq_true.mp hall (u, v) hmem
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrow
        have hvNull : auto.nullable.getD v false = true :=
          hrow.1.resolve_left (by simp [hnull])
        exact .nil hvNull
    | cons a rest ih =>
      intro u v huLt hvis haw
      cases haw with
      | cons hstep haw' =>
        have hmem : (u, v) ∈ (collectSubSim auto q1 q2).toList :=
          Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
        have hrow := List.all_eq_true.mp hall (u, v) hmem
        simp only [Bool.and_eq_true] at hrow
        obtain ⟨hlist, hu'Lt⟩ := hwf.stepMemList u huLt a _ hstep
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hlist
        have h2 := Array.all_eq_true.mp hrow.2 idx hidx
        have heq' : (auto.stepList.getD u #[])[idx] = (a, _) := heq
        rw [heq'] at h2
        cases hvStep : (auto.step.getD v {})[a]? with
        | none => rw [hvStep] at h2; cases h2
        | some v' =>
          rw [hvStep] at h2
          exact .cons hvStep (ih _ v' hu'Lt h2 haw')
  exact fun w haw => hinv w q1 q2 hq1 hstart haw

private theorem checkChainSim_sound {p : Problem} {c : CoreTBox p} {auto : RoleAuto}
    (hwf : AutoWf c auto) {body : Array Nat} {hInit : Nat}
    (hbodyLt : ∀ i (hi : i < body.size), body[i] < c.table.roles.size)
    (hsim : checkChainSim auto body hInit = true) :
    ∀ (i : Nat) (_hi : i < body.size) (qc qt : Nat) (u : List Nat) (ws : List (List Nat)),
      qc < auto.numStates →
      (collectChainSim auto body hInit).contains (i, qc, qt) = true →
      AutoWord auto qc u →
      ws.length = body.size - (i + 1) →
      (∀ k (hk : k < ws.length),
        AutoWord auto (auto.init.getD (body.getD (i + 1 + k) 0) 0) ws[k]) →
      AutoWord auto qt (u ++ ws.flatten) := by
  unfold checkChainSim at hsim
  split at hsim
  · rename_i hpos
    simp only [Bool.and_eq_true] at hsim
    obtain ⟨_, hall⟩ := hsim
    -- Nested induction: outer on `rem = body.size - (i + 1)`, inner on `u`.
    have hmain : ∀ rem i (hi : i < body.size), body.size - (i + 1) = rem →
        ∀ (u : List Nat) (qc qt : Nat) (ws : List (List Nat)), qc < auto.numStates →
        (collectChainSim auto body hInit).contains (i, qc, qt) = true →
        AutoWord auto qc u →
        ws.length = rem →
        (∀ k (hk : k < ws.length),
          AutoWord auto (auto.init.getD (body.getD (i + 1 + k) 0) 0) ws[k]) →
        AutoWord auto qt (u ++ ws.flatten) := by
      intro rem
      induction rem with
      | zero =>
        intro i hi hrem u
        induction u with
        | nil =>
          intro qc qt ws _ hvis haw hlen _
          cases ws with
          | cons _ _ => simp at hlen
          | nil =>
            cases haw with
            | nil hnull =>
              have hmem : (i, qc, qt) ∈ (collectChainSim auto body hInit).toList :=
                Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
              have hrow := List.all_eq_true.mp hall (i, qc, qt) hmem
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrow
              have hltF : ¬ i + 1 < body.size := by omega
              have h1 := hrow.1.resolve_left (by simp [hnull])
              simp only [hltF, ↓reduceIte] at h1
              exact .nil h1
        | cons a rest ihu =>
          intro qc qt ws hqcLt hvis haw hlen hws
          cases haw with
          | cons hstep haw' =>
            have hmem : (i, qc, qt) ∈ (collectChainSim auto body hInit).toList :=
              Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
            have hrow := List.all_eq_true.mp hall (i, qc, qt) hmem
            simp only [Bool.and_eq_true] at hrow
            obtain ⟨hlist, hqc'Lt⟩ := hwf.stepMemList qc hqcLt a _ hstep
            obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hlist
            have h2 := Array.all_eq_true.mp hrow.2 idx hidx
            have heq' : (auto.stepList.getD qc #[])[idx] = (a, _) := heq
            rw [heq'] at h2
            cases hqtStep : (auto.step.getD qt {})[a]? with
            | none => rw [hqtStep] at h2; cases h2
            | some qt' =>
              rw [hqtStep] at h2
              exact .cons hqtStep (ihu _ qt' ws hqc'Lt h2 haw' hlen hws)
      | succ rem' ihRem =>
        intro i hi hrem u
        induction u with
        | nil =>
          intro qc qt ws _ hvis haw hlen hws
          cases ws with
          | nil => simp at hlen
          | cons w0 wtail =>
            cases haw with
            | nil hnull =>
              have hmem : (i, qc, qt) ∈ (collectChainSim auto body hInit).toList :=
                Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
              have hrow := List.all_eq_true.mp hall (i, qc, qt) hmem
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrow
              have hltT : i + 1 < body.size := by omega
              have h1 := hrow.1.resolve_left (by simp [hnull])
              simp only [hltT, ↓reduceIte] at h1
              have hnextGet : body[i + 1]! = body[i + 1] := by
                simp [getElem!_pos, hltT]
              rw [hnextGet] at h1
              have hqNxtLt : auto.init.getD body[i + 1] 0 < auto.numStates :=
                hwf.initLt body[i + 1] (hbodyLt (i + 1) hltT)
              have hw0 : AutoWord auto (auto.init.getD body[i + 1] 0) w0 := by
                have h0 := hws 0 (by simp)
                have hgd : body.getD (i + 1 + 0) 0 = body[i + 1] := by
                  simp [Array.getD_eq_getD_getElem?, hltT]
                rw [hgd] at h0
                exact h0
              have hwtail : ∀ k (hk : k < wtail.length),
                  AutoWord auto (auto.init.getD (body.getD (i + 1 + 1 + k) 0) 0) wtail[k] := by
                intro k hk
                have hk' := hws (k + 1) (by simp; omega)
                have heqIdx : i + 1 + (k + 1) = i + 1 + 1 + k := by omega
                rw [heqIdx] at hk'
                exact hk'
              simpa only [List.nil_append, List.flatten_cons] using
                ihRem (i + 1) hltT (by omega) w0 (auto.init.getD body[i + 1] 0) qt wtail
                  hqNxtLt h1 hw0 (by simp at hlen; omega) hwtail
        | cons a rest ihu =>
          intro qc qt ws hqcLt hvis haw hlen hws
          cases haw with
          | cons hstep haw' =>
            have hmem : (i, qc, qt) ∈ (collectChainSim auto body hInit).toList :=
              Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
            have hrow := List.all_eq_true.mp hall (i, qc, qt) hmem
            simp only [Bool.and_eq_true] at hrow
            obtain ⟨hlist, hqc'Lt⟩ := hwf.stepMemList qc hqcLt a _ hstep
            obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hlist
            have h2 := Array.all_eq_true.mp hrow.2 idx hidx
            have heq' : (auto.stepList.getD qc #[])[idx] = (a, _) := heq
            rw [heq'] at h2
            cases hqtStep : (auto.step.getD qt {})[a]? with
            | none => rw [hqtStep] at h2; cases h2
            | some qt' =>
              rw [hqtStep] at h2
              exact .cons hqtStep (ihu _ qt' ws hqc'Lt h2 haw' hlen hws)
    intro i hi qc qt u ws hqcLt hvis haw hlen hws
    exact hmain (body.size - (i + 1)) i hi rfl u qc qt ws hqcLt hvis haw hlen hws
  · cases hsim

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

private theorem mapM_lookupRole_lt {t : Table} {rs : List Sabrina.ALC.OrientedRole} {ws : List Nat}
    (h : rs.mapM (t.lookupRole ·) = some ws) : ∀ r ∈ ws, r < t.roles.size := by
  induction rs generalizing ws with
  | nil => simp [List.mapM_nil, pure] at h; subst h; simp
  | cons a tl ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : t.lookupRole a with
    | none => simp [ha] at h
    | some ir =>
      simp only [ha] at h
      cases htl : tl.mapM (t.lookupRole ·) with
      | none => simp [htl] at h
      | some rest =>
        simp only [htl, pure, Option.some.injEq] at h; subst h
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact Table.lt_of_getElem? (Table.lookupRole_spec ha)
        · exact ih htl r hmem

private theorem checkChainSim_flatten {p : Problem} {c : CoreTBox p} {auto : RoleAuto}
    (hwf : AutoWf c auto) {body : List Nat} {hInit : Nat}
    (hbodyLt : ∀ r ∈ body, r < c.table.roles.size)
    (hsim : checkChainSim auto body.toArray hInit = true)
    (us : List (List Nat)) (hlen : us.length = body.length)
    (hus : ∀ k (hk : k < us.length),
      AutoWord auto (auto.init.getD (body.toArray.getD k 0) 0) us[k]) :
    AutoWord auto hInit us.flatten := by
  cases body with
  | nil => simp [checkChainSim] at hsim
  | cons b0 brest =>
    cases us with
    | nil => simp at hlen
    | cons u0 utail =>
      have hpos : 0 < (b0 :: brest).toArray.size := by simp
      have hstart : (collectChainSim auto (b0 :: brest).toArray hInit).contains
          (0, auto.init.getD (b0 :: brest).toArray[0] 0, hInit) = true := by
        unfold checkChainSim at hsim
        simp only [hpos, ↓reduceDIte, Bool.and_eq_true] at hsim
        exact hsim.1
      have harrLt : ∀ i (hi : i < (b0 :: brest).toArray.size),
          (b0 :: brest).toArray[i] < c.table.roles.size := fun i hi =>
        hbodyLt _ (by simp)
      have hu0 : AutoWord auto (auto.init.getD (b0 :: brest).toArray[0] 0) u0 := by
        have h0 := hus 0 (by simp)
        simpa [Array.getD_eq_getD_getElem?] using h0
      have hutail : ∀ k (hk : k < utail.length),
          AutoWord auto (auto.init.getD ((b0 :: brest).toArray.getD (0 + 1 + k) 0) 0) utail[k] := by
        intro k hk
        have hk' := hus (k + 1) (by simp; omega)
        have heq : 0 + 1 + k = k + 1 := by omega
        rw [heq]; exact hk'
      have hq0Lt := hwf.initLt _ (harrLt 0 hpos)
      simpa only [List.flatten_cons] using
        checkChainSim_sound hwf harrLt hsim 0 hpos _ hInit u0 utail hq0Lt hstart hu0
          (by simp at hlen ⊢; omega) hutail

/-- Headline soundness theorem for `certifyRoleAuto`: a passing certificate guarantees
    well-formedness, single-letter acceptance, subrole inclusion, and forward/converse
    chain closure for `RoleAuto`. -/
theorem certifyRoleAuto_sound {p : Problem} (c : CoreTBox p) (auto : RoleAuto)
    (h : certifyRoleAuto c auto = true) : RoleAutoCert c auto := by
  unfold certifyRoleAuto at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hwfB, hsingleB⟩, hsubB⟩, hchB⟩ := h
  have hwf := checkAutoWf_sound hwfB
  refine ⟨hwf, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have h1 := allRangeRA_iff.mp hsingleB a ha
    cases hst : (auto.step.getD (auto.init.getD a 0) {})[a]? with
    | none => rw [hst] at h1; cases h1
    | some q' =>
      rw [hst] at h1
      exact .cons hst (.nil h1)
  · intro rs hrs ir is_ hir his
    have h1 := List.all_eq_true.mp hsubB rs hrs
    rw [hir, his] at h1
    simp only [Bool.and_eq_true] at h1
    have hirLt : ir < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hir)
    have hinvLt : c.index.inverse.getD ir ir < c.table.roles.size := (c.index_inverse_sound hirLt).1
    exact ⟨checkSubSim_sound hwf (hwf.initLt ir hirLt) h1.1,
           checkSubSim_sound hwf (hwf.initLt _ hinvLt) h1.2⟩
  · intro ch hch ih ws hih hws us hlen hus
    have h1 := List.all_eq_true.mp hchB ch hch
    rw [hih, hws] at h1
    simp only [Bool.and_eq_true] at h1
    exact checkChainSim_flatten hwf (mapM_lookupRole_lt hws) h1.1 us hlen hus
  · intro ch hch ih ws hih hws us hlen hus
    have h1 := List.all_eq_true.mp hchB ch hch
    rw [hih, hws] at h1
    simp only [Bool.and_eq_true] at h1
    have hconvLt : ∀ r ∈ ws.reverse.map (fun r => c.index.inverse.getD r r),
        r < c.table.roles.size := by
      intro r hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact (c.index_inverse_sound (mapM_lookupRole_lt hws r0 (List.mem_reverse.mp hr0))).1
    exact checkChainSim_flatten hwf hconvLt h1.2 us hlen hus

/-! ### 4. Kernel-Verified Soundness Certificate (`certifyRoleAutoSound`) -/

/-- Semantic soundness of `RoleAuto`: every word accepted from `auto.init[r]` entails
    `c.role r` in every model of `p`. -/
def RoleAutoSound {p : Problem} (c : CoreTBox p) (auto : RoleAuto) : Prop :=
  ∀ {dm : DatatypeMap} (i : Interpretation dm), p.Models i →
  ∀ r, r < c.table.roles.size →
  ∀ w, AutoWord auto (auto.init.getD r 0) w →
  ∀ x y, objPath i (w.map c.role) x y → holdsOriented i (c.role r) x y

/-- Structural well-formedness check for a standalone `RoleAuto` (without role `init` table). -/
private def checkDfaWf (dfa : RoleAuto) : Bool :=
  dfa.nullable.size == dfa.numStates &&
  dfa.step.size == dfa.numStates &&
  dfa.stepList.size == dfa.numStates &&
  allRangeRA dfa.numStates fun q =>
    let m := dfa.step.getD q {}
    let arr := dfa.stepList.getD q #[]
    m.toList.all (fun (a, q') => arr.contains (a, q') && q' < dfa.numStates) &&
    arr.all (fun (a, q') => m[a]? == some q' && q' < dfa.numStates)

private structure DfaWf (dfa : RoleAuto) : Prop where
  stepMemList : ∀ q, q < dfa.numStates → ∀ a q',
    (dfa.step.getD q {})[a]? = some q' →
    (a, q') ∈ (dfa.stepList.getD q #[]).toList ∧ q' < dfa.numStates
  listMemStep : ∀ q, q < dfa.numStates → ∀ a q',
    (a, q') ∈ (dfa.stepList.getD q #[]).toList →
    (dfa.step.getD q {})[a]? = some q' ∧ q' < dfa.numStates

private theorem checkDfaWf_sound {dfa : RoleAuto} (h : checkDfaWf dfa = true) : DfaWf dfa := by
  unfold checkDfaWf at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨_, _⟩, _⟩, hqAll⟩ := h
  refine ⟨?_, ?_⟩
  · intro q hq a q' hstep
    have hqOk := allRangeRA_iff.mp hqAll q hq
    simp only [Bool.and_eq_true] at hqOk
    have hmem : (a, q') ∈ (dfa.step.getD q {}).toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hstep
    have h1 := List.all_eq_true.mp hqOk.1 (a, q') hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h1.1), h1.2⟩
  · intro q hq a q' hmem
    have hqOk := allRangeRA_iff.mp hqAll q hq
    simp only [Bool.and_eq_true] at hqOk
    have h1 := Array.all_eq_true.mp hqOk.2
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    have h2 := h1 idx hidx
    have heq' : (dfa.stepList.getD q #[])[idx] = (a, q') := heq
    rw [heq'] at h2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    exact h2

/-- Cross-automaton simulation BFS: reachable pairs `(u, v)` from `(q1, q2)` with `u ∈ a1`, `v ∈ a2`. -/
private def collectSubSimCross (a1 a2 : RoleAuto) (q1 q2 : Nat) : Std.HashSet (Nat × Nat) := Id.run do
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
private def checkSubSimCross (a1 a2 : RoleAuto) (q1 q2 : Nat) : Bool :=
  let vis := collectSubSimCross a1 a2 q1 q2
  vis.contains (q1, q2) &&
  vis.toList.all fun (u, v) =>
    (!a1.nullable.getD u false || a2.nullable.getD v false) &&
    (a1.stepList.getD u #[]).all fun (a, u') =>
      match (a2.step.getD v {})[a]? with
      | some v' => vis.contains (u', v')
      | none => false

private theorem checkSubSimCross_sound {a1 a2 : RoleAuto}
    (hwf1 : DfaWf a1) {q1 q2 : Nat} (hq1 : q1 < a1.numStates)
    (hsim : checkSubSimCross a1 a2 q1 q2 = true) :
    ∀ w, AutoWord a1 q1 w → AutoWord a2 q2 w := by
  unfold checkSubSimCross at hsim
  simp only [Bool.and_eq_true] at hsim
  obtain ⟨hstart, hall⟩ := hsim
  have hinv : ∀ w u v, u < a1.numStates →
      (collectSubSimCross a1 a2 q1 q2).contains (u, v) = true →
      AutoWord a1 u w → AutoWord a2 v w := by
    intro w
    induction w with
    | nil =>
      intro u v _ hvis haw
      cases haw with
      | nil hnull =>
        have hmem : (u, v) ∈ (collectSubSimCross a1 a2 q1 q2).toList :=
          Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
        have hrow := List.all_eq_true.mp hall (u, v) hmem
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrow
        exact .nil (hrow.1.resolve_left (by simp [hnull]))
    | cons a rest ih =>
      intro u v huLt hvis haw
      cases haw with
      | cons hstep haw' =>
        have hmem : (u, v) ∈ (collectSubSimCross a1 a2 q1 q2).toList :=
          Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp hvis)
        have hrow := List.all_eq_true.mp hall (u, v) hmem
        simp only [Bool.and_eq_true] at hrow
        obtain ⟨hlist, hu'Lt⟩ := hwf1.stepMemList u huLt a _ hstep
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hlist
        have h2 := Array.all_eq_true.mp hrow.2 idx hidx
        have heq' : (a1.stepList.getD u #[])[idx] = (a, _) := heq
        rw [heq'] at h2
        cases hvStep : (a2.step.getD v {})[a]? with
        | none => rw [hvStep] at h2; cases h2
        | some v' =>
          rw [hvStep] at h2
          exact .cons hvStep (ih _ v' hu'Lt h2 haw')
  exact fun w haw => hinv w q1 q2 hq1 hstart haw

/-- Untrusted BFS computing shortest ε-distances and parent pointers from `src`. -/
private def computeEpsDist (n : Nat) (eps : Array (Array Nat)) (src : Nat) :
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
private def verifyEpsParent (n : Nat) (eps : Array (Array Nat)) (src : Nat)
    (dist : Array (Option Nat)) (parent : Array Nat) : Bool :=
  dist.size == n && parent.size == n &&
  allRangeRA n fun w =>
    match dist.getD w none with
    | none => true
    | some 0 => w == src
    | some (d + 1) =>
      let u := parent.getD w 0
      u < n && dist.getD u none == some d && (eps.getD u #[]).contains w

private theorem verifyEpsParent_sound {n src : Nat} {eps : Array (Array Nat)}
    {dist : Array (Option Nat)} {parent : Array Nat}
    {P : Nat → Prop}
    (hver : verifyEpsParent n eps src dist parent = true)
    (heps : ∀ u v, u < n → v ∈ (eps.getD u #[]).toList → P v → P u) :
    ∀ d w, w < n → dist.getD w none = some d → P w → P src := by
  unfold verifyEpsParent at hver
  simp only [Bool.and_eq_true, beq_iff_eq] at hver
  obtain ⟨⟨_, _⟩, hall⟩ := hver
  intro d
  induction d with
  | zero =>
    intro w hw hdw hpw
    have h1 := allRangeRA_iff.mp hall w hw
    rw [hdw] at h1
    rw [← beq_iff_eq.mp h1]
    exact hpw
  | succ d ih =>
    intro w hw hdw hpw
    have h1 := allRangeRA_iff.mp hall w hw
    rw [hdw] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    obtain ⟨⟨huLt, hdu⟩, hmem⟩ := h1
    exact ih (parent.getD w 0) huLt hdu
      (heps (parent.getD w 0) w huLt (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hmem)) hpw)

private def checkChainOne (ix : CoreTBox.Index) (r mode : Nat) (rem : List Nat)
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
private def checkChainMatches {p : Problem} (c : CoreTBox p) (ix : CoreTBox.Index)
    (r mode : Nat) (rem : List Nat) : Bool :=
  let t := c.table
  p.chains.any fun ch =>
    match t.lookupRole (ch.head, false), ch.body.mapM (t.lookupRole ·) with
    | some ih, some ws =>
      let ihInv := ix.inverse.getD ih ih
      let conv := ws.reverse.map fun x => ix.inverse.getD x x
      checkChainOne ix r mode rem ih ws || checkChainOne ix r mode rem ihInv conv
    | _, _ => false

private theorem objPath_append_ra {dm : DatatypeMap} (i : Interpretation dm)
    (u v : List Sabrina.ALC.OrientedRole) (x z : i.Object) :
    objPath i (u ++ v) x z ↔ ∃ y, objPath i u x y ∧ objPath i v y z := by
  induction u generalizing x with
  | nil =>
    simp only [List.nil_append, objPath]
    exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | cons a rest ih =>
    simp only [List.cons_append, objPath]
    constructor
    · rintro ⟨w, haw, hrest⟩
      obtain ⟨y, hu, hv⟩ := (ih w).mp hrest
      exact ⟨y, ⟨w, haw, hu⟩, hv⟩
    · rintro ⟨y, ⟨w, haw, hu⟩, hv⟩
      exact ⟨w, haw, (ih w).mpr ⟨y, hu, hv⟩⟩

private theorem mapM_lookupRole_spec_ra {t : Table} {bs : List Sabrina.ALC.OrientedRole} {ws : List Nat}
    (h : bs.mapM (t.lookupRole ·) = some ws) :
    (∀ r ∈ ws, r < t.roles.size) ∧ ws.map (fun r => t.roles.getD r ("", false)) = bs := by
  induction bs generalizing ws with
  | nil => simp [List.mapM_nil, pure] at h; subst h; simp
  | cons a tl ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : t.lookupRole a with
    | none => simp [ha] at h
    | some ir =>
      simp only [ha] at h
      cases htl : tl.mapM (t.lookupRole ·) with
      | none => simp [htl] at h
      | some rest =>
        simp only [htl, pure, Option.some.injEq] at h; subst h
        obtain ⟨hlt, hmap⟩ := ih htl
        have hspec := Table.lookupRole_spec ha
        refine ⟨fun r hr => ?_, ?_⟩
        · rcases List.mem_cons.mp hr with rfl | hm
          · exact Table.lt_of_getElem? hspec
          · exact hlt r hm
        · rw [List.map_cons, hmap]; simp [Array.getD_eq_getD_getElem?, hspec]

private theorem checkChainMatches_sound {p : Problem} (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) (hm : p.Models i) {r mode : Nat} {rem : List Nat}
    (h : checkChainMatches c c.index r mode rem = true) :
    (mode = 0 → ∀ x y z, holdsOriented i (c.role r) x y → holdsOriented i (c.role r) y z →
      holdsOriented i (c.role r) x z) ∧
    (mode = 1 → ∀ x y, objPath i (rem.map c.role) x y → holdsOriented i (c.role r) x y) ∧
    (mode = 2 → ∀ x y z, objPath i (rem.map c.role) x y → holdsOriented i (c.role r) y z →
      holdsOriented i (c.role r) x z) ∧
    (mode = 3 → ∀ w x y, holdsOriented i (c.role r) w x → objPath i (rem.map c.role) x y →
      holdsOriented i (c.role r) w y) := by
  unfold checkChainMatches at h
  obtain ⟨ch, hch, hchk⟩ := List.any_eq_true.mp h
  cases hih : c.table.lookupRole (ch.head, false) with
  | none => rw [hih] at hchk; simp at hchk
  | some ih =>
    cases hws : ch.body.mapM (c.table.lookupRole ·) with
    | none => rw [hih, hws] at hchk; simp at hchk
    | some ws =>
      rw [hih, hws] at hchk; dsimp only at hchk
      have hspecIh := Table.lookupRole_spec hih
      have hihLt : ih < c.table.roles.size := Table.lt_of_getElem? hspecIh
      obtain ⟨hwsLt, hwsMap⟩ := mapM_lookupRole_spec_ra hws
      have hfwd : ∀ x y, objPath i (ws.map c.role) x y → holdsOriented i (c.role ih) x y := by
        intro x y hp
        have hmapEq : ws.map c.role = ch.body := hwsMap
        rw [hmapEq] at hp
        have := hm.chains ch hch x y hp
        rw [c.role_eq_of_getElem? hspecIh]; exact this
      have hrev : ∀ x y,
          objPath i ((ws.reverse.map fun x => c.index.inverse.getD x x).map c.role) x y →
          holdsOriented i (c.role (c.index.inverse.getD ih ih)) x y := by
        intro x y hp
        have hmap : (ws.reverse.map fun x => c.index.inverse.getD x x).map c.role =
            RoleChains.TransitivePaths.flipWord (ws.map c.role) := by
          unfold RoleChains.TransitivePaths.flipWord
          rw [List.map_reverse, List.map_reverse, List.map_map, List.map_map]
          congr 1; apply List.map_congr_left
          intro a ha; exact (c.index_inverse_sound (hwsLt a ha)).2
        rw [hmap] at hp
        have h1 := hfwd y x ((objPath_flip_iff i (ws.map c.role) y x).mp hp)
        have hinv := (c.index_inverse_sound hihLt).2
        rw [hinv]
        rcases hcih : c.role ih with ⟨_, b⟩
        rw [hcih] at h1
        cases b <;> exact h1
      have hpair : ∃ (h0 : Nat) (w0 : List Nat),
          (∀ x y, objPath i (w0.map c.role) x y → holdsOriented i (c.role h0) x y) ∧
          checkChainOne c.index r mode rem h0 w0 = true := by
        rcases Bool.or_eq_true_iff.mp hchk with h1 | h2
        · exact ⟨ih, ws, hfwd, h1⟩
        · exact ⟨c.index.inverse.getD ih ih, ws.reverse.map (fun x => c.index.inverse.getD x x), hrev, h2⟩
      obtain ⟨h0, w0, hchain0, hcond⟩ := hpair
      unfold checkChainOne at hcond
      obtain ⟨hsupH, hmode⟩ := Bool.and_eq_true_iff.mp hcond
      have hHR : ∀ x y, holdsOriented i (c.role h0) x y → holdsOriented i (c.role r) x y :=
        c.index_superRoles_sound i hm (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hsupH))
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hm0; subst hm0
        cases w0 with
        | nil => simp at hmode
        | cons b0 tl =>
          cases tl with
          | nil => simp at hmode
          | cons b1 tl2 =>
            cases tl2 with
            | cons _ _ => simp at hmode
            | nil =>
              simp only [Bool.and_eq_true] at hmode
              intro x y z hxy hyz
              have h1 := c.index_superRoles_sound i hm
                (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hmode.1)) x y hxy
              have h2 := c.index_superRoles_sound i hm
                (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hmode.2)) y z hyz
              exact hHR x z (hchain0 x z ⟨y, h1, z, h2, rfl⟩)
      · intro hm1; subst hm1
        have hwEq : w0 = rem := beq_iff_eq.mp hmode
        subst hwEq
        intro x y hp; exact hHR x y (hchain0 x y hp)
      · intro hm2; subst hm2
        cases hrevW : w0.reverse with
        | nil => rw [hrevW] at hmode; cases hmode
        | cons bLast revInit =>
          rw [hrevW] at hmode
          obtain ⟨hremEq, hsupB⟩ := Bool.and_eq_true_iff.mp hmode
          have hwEq : w0 = rem ++ [bLast] := by
            have := congrArg List.reverse hrevW
            simp only [List.reverse_reverse, List.reverse_cons] at this
            rw [this, beq_iff_eq.mp hremEq]
          intro x y z hxy hyz
          have h2 := c.index_superRoles_sound i hm
            (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hsupB)) y z hyz
          apply hHR x z (hchain0 x z ?_)
          rw [hwEq, List.map_append, List.map_singleton]
          exact (objPath_append_ra i _ _ x z).mpr ⟨y, hxy, z, h2, rfl⟩
      · intro hm3; subst hm3
        cases w0 with
        | nil => simp at hmode
        | cons b0 rest =>
          obtain ⟨hremEq, hsupB⟩ := Bool.and_eq_true_iff.mp hmode
          have hrestEq : rest = rem := beq_iff_eq.mp hremEq
          subst hrestEq
          intro w x y hwx hxy
          have h1 := c.index_superRoles_sound i hm
            (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hsupB)) w x hwx
          exact hHR w y (hchain0 w y ⟨x, h1, hxy⟩)

private def isNonSpliceTag : NfaTag → Bool
  | .splice .. => false
  | _ => true

/-- Check one local complex NFA witness against `tags`, `p.chains`, `ix.superRoles`, and `auto`. -/
private def checkLocalNfa {p : Problem} (c : CoreTBox p) (ix : CoreTBox.Index)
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
private def checkSubsetDfa (auto : RoleAuto) (r : Nat) (nfa : LocalNfaCert) (dfa0 : SubsetDfaCert) : Bool :=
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
private def checkSimpleRole (ix : CoreTBox.Index) (auto : RoleAuto) (r : Nat) : Bool :=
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

private def baseTagSem {p : Problem} (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (r : Nat) : NfaTag → i.Object → i.Object → Prop
  | .start, x, z => holdsOriented i (c.role r) x z
  | .accept, x, z => ∀ w, holdsOriented i (c.role r) w x → holdsOriented i (c.role r) w z
  | .suffix rem dst, x, z =>
      ∃ y, objPath i (rem.map c.role) x y ∧
        (if dst == 0 then holdsOriented i (c.role r) y z
         else ∀ w, holdsOriented i (c.role r) w y → holdsOriented i (c.role r) w z)
  | .splice .., _, _ => False

private def nfaTagSem {p : Problem} (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (auto : RoleAuto) (r : Nat) (tags : Array NfaTag) (u : Nat) (x z : i.Object) : Prop :=
  match tags.getD u .start with
  | .splice _ qB dst =>
      ∃ uWord y, AutoWord auto qB uWord ∧ objPath i (uWord.map c.role) x y ∧
        baseTagSem c i r (tags.getD dst .start) y z
  | tag => baseTagSem c i r tag x z

private theorem nfaTagSem_of_nonSplice {p : Problem} (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) (auto : RoleAuto) (r : Nat) (tags : Array NfaTag) (u : Nat)
    (hns : isNonSpliceTag (tags.getD u .start) = true) (x z : i.Object) :
    nfaTagSem c i auto r tags u x z ↔ baseTagSem c i r (tags.getD u .start) x z := by
  unfold nfaTagSem
  cases ht : tags.getD u .start with
  | splice _ _ _ => rw [ht] at hns; cases hns
  | _ => exact Iff.rfl

private theorem checkSimpleRole_sound {p : Problem} (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) (hm : p.Models i) {auto : RoleAuto} (hwf : AutoWf c auto)
    {r : Nat} (hr : r < c.table.roles.size) (h : checkSimpleRole c.index auto r = true) :
    ∀ w, AutoWord auto (auto.init.getD r 0) w →
    ∀ x y, objPath i (w.map c.role) x y → holdsOriented i (c.role r) x y := by
  unfold checkSimpleRole at h
  obtain ⟨hnotNull, hall⟩ := Bool.and_eq_true_iff.mp h
  intro w haw x y hp
  cases haw with
  | nil hnull => rw [hnull] at hnotNull; cases hnotNull
  | @cons _ a q1 rest hstep haw' =>
    obtain ⟨hmem, hq1Lt⟩ := hwf.stepMemList _ (hwf.initLt r hr) a q1 hstep
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    have hrow := Array.all_eq_true.mp hall idx hidx
    have heq' : (auto.stepList.getD (auto.init.getD r 0) #[])[idx] = (a, q1) := heq
    rw [heq'] at hrow
    obtain ⟨hsup, hemp⟩ := Bool.and_eq_true_iff.mp hrow
    cases haw' with
    | nil _ =>
      obtain ⟨z, haz, hzEq⟩ := hp
      cases hzEq
      exact c.index_superRoles_sound i hm
        (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hsup)) x y haz
    | @cons _ b q2 _ hstep2 _ =>
      obtain ⟨hmem2, _⟩ := hwf.stepMemList q1 hq1Lt b q2 hstep2
      rw [Array.isEmpty_iff.mp hemp] at hmem2
      simp at hmem2

private theorem checkLocalNfa_sound {p : Problem} (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) (hm : p.Models i) {auto : RoleAuto} {rankOf : Array Nat}
    {k r : Nat} {nfa : LocalNfaCert}
    (hih : ∀ b, b < c.table.roles.size → rankOf.getD b k < k →
      ∀ w, AutoWord auto (auto.init.getD b 0) w →
      ∀ x y, objPath i (w.map c.role) x y → holdsOriented i (c.role b) x y)
    (h : checkLocalNfa c c.index auto rankOf k r nfa = true) :
    2 ≤ nfa.numStates ∧
    (∀ x z, nfaTagSem c i auto r nfa.tags 0 x z ↔ holdsOriented i (c.role r) x z) ∧
    (∀ x, nfaTagSem c i auto r nfa.tags 1 x x) ∧
    (∀ u v, u < nfa.numStates → v ∈ (nfa.eps.getD u #[]).toList →
      ∀ x z, nfaTagSem c i auto r nfa.tags v x z → nfaTagSem c i auto r nfa.tags u x z) ∧
    (∀ u a v, u < nfa.numStates → (a, v) ∈ (nfa.trans.getD u #[]).toList →
      ∀ x y z, holdsOriented i (c.role a) x y →
        nfaTagSem c i auto r nfa.tags v y z → nfaTagSem c i auto r nfa.tags u x z) := by
  unfold checkLocalNfa at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hge2, htagSz⟩, _⟩, _⟩, ht0⟩, ht1⟩, hspl⟩, hepsAll⟩, htrAll⟩ := h
  have ht0' : nfa.tags.getD 0 .start = .start := by
    have h0 : 0 < nfa.tags.size := by omega
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0, Option.getD_some] at ht0 ⊢
    exact ht0
  refine ⟨hge2, ?_, ?_, ?_, ?_⟩
  · intro x z; unfold nfaTagSem; rw [ht0']; exact Iff.rfl
  · intro x; unfold nfaTagSem; rw [ht1]; exact fun _ h => h
  · -- ε-transitions
    intro u v huLt hvMem x z hvSem
    have hrow := allRangeRA_iff.mp hepsAll u huLt
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hvMem
    have hcond := Array.all_eq_true.mp hrow idx hidx
    have heq' : (nfa.eps.getD u #[])[idx] = v := heq
    rw [heq'] at hcond
    obtain ⟨hvLt, hmatch⟩ := Bool.and_eq_true_iff.mp hcond
    have hvLt' : v < nfa.numStates := decide_eq_true_eq.mp hvLt
    unfold nfaTagSem at hvSem ⊢
    cases htu : nfa.tags.getD u .start with
    | start =>
      rw [htu] at hmatch
      cases htv : nfa.tags.getD v .start with
      | start => rw [htv] at hmatch; cases hmatch
      | accept => rw [htv] at hmatch; cases hmatch
      | suffix rem dst =>
        rw [htv] at hmatch hvSem
        cases dst with
        | zero =>
          have hrr := (checkChainMatches_sound c i hm hmatch).2.2.1 rfl
          obtain ⟨y, hp, hyz⟩ := hvSem
          exact hrr x y z hp hyz
        | succ d' =>
          cases d' with
          | zero =>
            have hac := (checkChainMatches_sound c i hm hmatch).2.1 rfl
            obtain ⟨y, hp, hyz⟩ := hvSem
            exact hyz x (hac x y hp)
          | succ _ => cases hmatch
      | splice roleB qB dst =>
        rw [htv] at hmatch hvSem
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨⟨hqEq, hsupB⟩, hdstAcc⟩ := hmatch
        have hsplOk := allRangeRA_iff.mp hspl v hvLt'
        rw [htv] at hsplOk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsplOk
        obtain ⟨uWord, y, haw, hp, hbase⟩ := hvSem
        rw [hqEq] at haw
        have hrb := hih roleB hsplOk.1.1.1.1 hsplOk.1.1.1.2 uWord haw x y hp
        have hrr := c.index_superRoles_sound i hm
          (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hsupB)) x y hrb
        rw [hdstAcc] at hbase
        exact hbase x hrr
    | accept =>
      rw [htu] at hmatch
      cases htv : nfa.tags.getD v .start with
      | start =>
        rw [htv] at hmatch hvSem
        have htr := (checkChainMatches_sound c i hm hmatch).1 rfl
        intro w hwx; exact htr w x z hwx hvSem
      | accept => rw [htv] at hmatch; cases hmatch
      | suffix rem dst =>
        rw [htv] at hmatch hvSem
        cases dst with
        | zero => cases hmatch
        | succ d' =>
          cases d' with
          | zero =>
            have hlr := (checkChainMatches_sound c i hm hmatch).2.2.2 rfl
            obtain ⟨y, hp, hyz⟩ := hvSem
            intro w hwx; exact hyz w (hlr w x y hwx hp)
          | succ _ => cases hmatch
      | splice _ _ _ => rw [htv] at hmatch; cases hmatch
    | suffix rem dst0 =>
      rw [htu] at hmatch
      cases htv : nfa.tags.getD v .start with
      | splice roleB qB dst =>
        rw [htv] at hmatch hvSem
        cases rem with
        | nil => cases hmatch
        | cons b rest =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          obtain ⟨⟨rfl, hqEq⟩, hdstMatch⟩ := hmatch
          have hsplOk := allRangeRA_iff.mp hspl v hvLt'
          rw [htv] at hsplOk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsplOk
          obtain ⟨uWord, y, haw, hp, hbase⟩ := hvSem
          rw [hqEq] at haw
          have hrb := hih roleB hsplOk.1.1.1.1 hsplOk.1.1.1.2 uWord haw x y hp
          cases rest with
          | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte, beq_iff_eq] at hdstMatch
            rw [hdstMatch] at hbase
            refine ⟨y, ⟨y, hrb, rfl⟩, ?_⟩
            cases dst0 <;> exact hbase
          | cons r2 rs =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hdstMatch
            rw [hdstMatch] at hbase
            obtain ⟨y2, hp2, hy2z⟩ := hbase
            exact ⟨y2, ⟨y, hrb, hp2⟩, hy2z⟩
      | start => rw [htv] at hmatch; cases rem <;> cases hmatch
      | accept => rw [htv] at hmatch; cases rem <;> cases hmatch
      | suffix _ _ => rw [htv] at hmatch; cases rem <;> cases hmatch
    | splice roleB qB dst =>
      rw [htu] at hmatch
      have hsplOk := allRangeRA_iff.mp hspl u huLt
      rw [htu] at hsplOk
      simp only [Bool.and_eq_true] at hsplOk
      have hcond' : (v == dst && auto.nullable.getD qB false) = true := by
        cases htv : nfa.tags.getD v .start <;> rw [htv] at hmatch <;> exact hmatch
      obtain ⟨hveq, hnull⟩ := Bool.and_eq_true_iff.mp hcond'
      have hveq' : v = dst := beq_iff_eq.mp hveq
      subst hveq'
      have hns := hsplOk.2
      cases htv : nfa.tags.getD v .start with
      | splice _ _ _ => rw [htv] at hns; cases hns
      | start => rw [htv] at hvSem; exact ⟨[], x, .nil hnull, rfl, by rw [htv]; exact hvSem⟩
      | accept => rw [htv] at hvSem; exact ⟨[], x, .nil hnull, rfl, by rw [htv]; exact hvSem⟩
      | suffix _ _ => rw [htv] at hvSem; exact ⟨[], x, .nil hnull, rfl, by rw [htv]; exact hvSem⟩
  · -- letter transitions
    intro u a v huLt havMem x y z hxy hvSem
    have hrow := allRangeRA_iff.mp htrAll u huLt
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem havMem
    have hcond := Array.all_eq_true.mp hrow idx hidx
    have heq' : (nfa.trans.getD u #[])[idx] = (a, v) := heq
    rw [heq'] at hcond
    obtain ⟨_, hmatch⟩ := Bool.and_eq_true_iff.mp hcond
    unfold nfaTagSem at hvSem ⊢
    cases htu : nfa.tags.getD u .start with
    | start =>
      rw [htu] at hmatch
      cases htv : nfa.tags.getD v .start with
      | accept =>
        rw [htv] at hmatch hvSem
        have hrr := c.index_superRoles_sound i hm
          (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hmatch)) x y hxy
        exact hvSem x hrr
      | start => rw [htv] at hmatch; cases hmatch
      | suffix _ _ => rw [htv] at hmatch; cases hmatch
      | splice _ _ _ => rw [htv] at hmatch; cases hmatch
    | splice roleB qB dst =>
      rw [htu] at hmatch
      cases htv : nfa.tags.getD v .start with
      | splice roleB' qB' dst' =>
        rw [htv] at hmatch hvSem
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨⟨rfl, rfl⟩, hstep⟩ := hmatch
        obtain ⟨uWord, y2, haw, hp, hbase⟩ := hvSem
        exact ⟨a :: uWord, y2, .cons hstep haw, ⟨y, hxy, hp⟩, hbase⟩
      | start => rw [htv] at hmatch; cases hmatch
      | accept => rw [htv] at hmatch; cases hmatch
      | suffix _ _ => rw [htv] at hmatch; cases hmatch
    | accept =>
      rw [htu] at hmatch
      cases htv : nfa.tags.getD v .start <;> rw [htv] at hmatch <;> cases hmatch
    | suffix _ _ =>
      rw [htu] at hmatch
      cases htv : nfa.tags.getD v .start <;> rw [htv] at hmatch <;> cases hmatch

private theorem checkSubsetDfa_sound {p : Problem} (c : CoreTBox p) {dm : DatatypeMap}
    (i : Interpretation dm) {auto : RoleAuto} (hwfAuto : AutoWf c auto)
    {r : Nat} (hr : r < c.table.roles.size) {nfa : LocalNfaCert} {dfa0 : SubsetDfaCert}
    (hge2 : 2 ≤ nfa.numStates)
    (h0 : ∀ x z, nfaTagSem c i auto r nfa.tags 0 x z ↔ holdsOriented i (c.role r) x z)
    (h1 : ∀ x, nfaTagSem c i auto r nfa.tags 1 x x)
    (heps : ∀ u v, u < nfa.numStates → v ∈ (nfa.eps.getD u #[]).toList →
      ∀ x z, nfaTagSem c i auto r nfa.tags v x z → nfaTagSem c i auto r nfa.tags u x z)
    (htrans : ∀ u a v, u < nfa.numStates → (a, v) ∈ (nfa.trans.getD u #[]).toList →
      ∀ x y z, holdsOriented i (c.role a) x y →
        nfaTagSem c i auto r nfa.tags v y z → nfaTagSem c i auto r nfa.tags u x z)
    (h : checkSubsetDfa auto r nfa dfa0 = true) :
    ∀ w, AutoWord auto (auto.init.getD r 0) w →
    ∀ x z, objPath i (w.map c.role) x z → holdsOriented i (c.role r) x z := by
  unfold checkSubsetDfa at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hmPos, hwf0B⟩, _⟩, ⟨⟨⟨hepsVer, hstartOk⟩, hqAll⟩, hsim⟩⟩ := h
  have hwf0 := checkDfaWf_sound hwf0B
  have hwfA : DfaWf auto := ⟨hwfAuto.stepMemList, hwfAuto.listMemStep⟩
  let epsData := (Array.range nfa.numStates).map fun u => computeEpsDist nfa.numStates nfa.eps u
  have hepsReach : ∀ u v, u < nfa.numStates → v < nfa.numStates →
      ((epsData.getD u (#[], #[])).1.getD v none).isSome = true →
      ∀ x z, nfaTagSem c i auto r nfa.tags v x z → nfaTagSem c i auto r nfa.tags u x z := by
    intro u v huLt hvLt hsome x z hvSem
    have hver := allRangeRA_iff.mp hepsVer u huLt
    cases hd : (epsData.getD u (#[], #[])).1.getD v none with
    | none => rw [hd] at hsome; cases hsome
    | some d =>
      exact verifyEpsParent_sound (P := fun s => nfaTagSem c i auto r nfa.tags s x z)
        hver (fun a b ha hb => heps a b ha hb x z) d v hvLt hd hvSem
  have hdfa0 : ∀ w q, q < dfa0.dfa.numStates → AutoWord dfa0.dfa q w →
      ∀ x z, objPath i (w.map c.role) x z →
      ∃ v ∈ (dfa0.sets.getD q #[]).toList, nfaTagSem c i auto r nfa.tags v x z := by
    intro w
    induction w with
    | nil =>
      intro q hqLt haw x z hp
      cases haw with
      | nil hnull =>
        have hqOk := allRangeRA_iff.mp hqAll q hqLt
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hqOk
        have hmem1 := hqOk.1.resolve_left (by simp [hnull])
        have hxz : x = z := hp
        subst hxz
        exact ⟨1, Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hmem1), h1 x⟩
    | cons a rest ih =>
      intro q hqLt haw x z hp
      cases haw with
      | @cons _ _ q' _ hstep haw' =>
        obtain ⟨y, hxy, hp'⟩ := hp
        obtain ⟨hlist, hq'Lt⟩ := hwf0.stepMemList q hqLt a q' hstep
        obtain ⟨v', hv'Mem, hv'Sem⟩ := ih q' hq'Lt haw' y z hp'
        have hqOk := allRangeRA_iff.mp hqAll q hqLt
        simp only [Bool.and_eq_true] at hqOk
        obtain ⟨idx1, hidx1, heq1⟩ := List.getElem_of_mem hlist
        have htrRow := Array.all_eq_true.mp hqOk.2 idx1 hidx1
        have heq1' : (dfa0.dfa.stepList.getD q #[])[idx1] = (a, q') := heq1
        rw [heq1'] at htrRow
        obtain ⟨idx2, hidx2, heq2⟩ := List.getElem_of_mem hv'Mem
        have hv'Ok := Array.all_eq_true.mp htrRow idx2 hidx2
        have heq2' : (dfa0.sets.getD q' #[])[idx2] = v' := heq2
        rw [heq2'] at hv'Ok
        obtain ⟨hv'Lt, hanyC⟩ := Bool.and_eq_true_iff.mp hv'Ok
        obtain ⟨ic, _, hcCond⟩ := Array.any_eq_true.mp hanyC
        rcases hpair : ((_ : Array (Nat × Nat))[ic]) with ⟨iv, it⟩
        rw [hpair] at hcCond
        dsimp only at hcCond
        split at hcCond
        · rename_i hiv
          obtain ⟨hvLt, htrCond⟩ := Bool.and_eq_true_iff.mp hcCond
          split at htrCond
          · rename_i hit
            let v := (dfa0.sets.getD q #[])[iv]
            let tv := (nfa.trans.getD v #[])[it]
            have htCond : tv.1 == a && decide (tv.2 < nfa.numStates) &&
                ((epsData.getD tv.2 (#[], #[])).1.getD v' none).isSome = true := htrCond
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htCond
            have hvIn : v ∈ (dfa0.sets.getD q #[]).toList :=
              Array.mem_toList_iff.mpr (Array.getElem_mem hiv)
            have htvIn : (a, tv.2) ∈ (nfa.trans.getD v #[]).toList := by
              have hm0 : tv ∈ (nfa.trans.getD v #[]).toList :=
                Array.mem_toList_iff.mpr (Array.getElem_mem hit)
              have heqPair : (a, tv.2) = tv := by
                cases htv : tv with
                | mk a' v1 =>
                  rw [htv] at htCond
                  exact congrArg (·, v1) htCond.1.1.symm
              rwa [heqPair]
            have hv1Sem := hepsReach tv.2 v' htCond.1.2 (decide_eq_true_eq.mp hv'Lt) htCond.2 y z hv'Sem
            exact ⟨v, hvIn, htrans v a tv.2 (decide_eq_true_eq.mp hvLt) htvIn x y z hxy hv1Sem⟩
          · cases htrCond
        · cases hcCond
  intro w haw x z hp
  have haw0 := checkSubSimCross_sound hwfA (hwfAuto.initLt r hr) hsim w haw
  obtain ⟨v, hvMem, hvSem⟩ := hdfa0 w 0 hmPos haw0 x z hp
  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hvMem
  have hst := Array.all_eq_true.mp hstartOk idx hidx
  have heq' : (dfa0.sets.getD 0 #[])[idx] = v := heq
  rw [heq'] at hst
  obtain ⟨hvLt, hsome⟩ := Bool.and_eq_true_iff.mp hst
  exact (h0 x z).mp (hepsReach 0 v (by omega) (decide_eq_true_eq.mp hvLt) hsome x z hvSem)

/-- Headline soundness theorem for `certifyRoleAutoSound`: a passing certificate guarantees
    that every word accepted from `auto.init[r]` semantically entails `c.role r`. -/
theorem certifyRoleAutoSound_sound {p : Problem} (c : CoreTBox p) (auto : RoleAuto)
    (wit : RoleAutoSoundWitness)
    (h : certifyRoleAutoSound c c.index auto wit = true) : RoleAutoSound c auto := by
  unfold certifyRoleAutoSound at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hwfB, hordSz⟩, hrankSz⟩, _⟩, hord1⟩, hord2⟩, hperRank⟩ := h
  have hwf := checkAutoWf_sound hwfB
  intro dm i hm
  -- Strong induction on rank `k < nRoles`.
  have hbyRank : ∀ k, k < c.table.roles.size →
      let r := wit.order.getD k 0
      ∀ w, AutoWord auto (auto.init.getD r 0) w →
      ∀ x y, objPath i (w.map c.role) x y → holdsOriented i (c.role r) x y := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkLt
      have h1 := allRangeRA_iff.mp hord1 k hkLt
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      let r := wit.order.getD k 0
      have hrLt : r < c.table.roles.size := h1.1
      have hchk := allRangeRA_iff.mp hperRank k hkLt
      cases hc : wit.certs.getD r .simple with
      | simple =>
        rw [hc] at hchk
        exact checkSimpleRole_sound c i hm hwf hrLt hchk
      | complex nfa dfa0 =>
        rw [hc] at hchk
        obtain ⟨hnfa, hsub⟩ := Bool.and_eq_true_iff.mp hchk
        have hih' : ∀ b, b < c.table.roles.size → wit.rankOf.getD b k < k →
            ∀ w, AutoWord auto (auto.init.getD b 0) w →
            ∀ x y, objPath i (w.map c.role) x y → holdsOriented i (c.role b) x y := by
          intro b hbLt hkb
          have h2 := allRangeRA_iff.mp hord2 b hbLt
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
          have hkb' : wit.rankOf.getD b c.table.roles.size < k := by
            have heq : wit.rankOf.getD b k = wit.rankOf.getD b c.table.roles.size := by
              simp [Array.getD_eq_getD_getElem?, hrankSz ▸ hbLt]
            rwa [← heq]
          have := ih (wit.rankOf.getD b c.table.roles.size) hkb' h2.1
          have hordEq : wit.order.getD (wit.rankOf.getD b c.table.roles.size) 0 = b := by
            have hlt' : wit.rankOf.getD b c.table.roles.size < wit.order.size := by omega
            have h2r := h2.2
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some] at h2r ⊢
            exact h2r
          rwa [hordEq] at this
        obtain ⟨hge2, h0, h1, heps, htr⟩ := checkLocalNfa_sound c i hm hih' hnfa
        exact checkSubsetDfa_sound c i hwf hrLt hge2 h0 h1 heps htr hsub
  intro r hrLt
  have h2 := allRangeRA_iff.mp hord2 r hrLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  have := hbyRank (wit.rankOf.getD r c.table.roles.size) h2.1
  have hordEq : wit.order.getD (wit.rankOf.getD r c.table.roles.size) 0 = r := by
    have hlt' : wit.rankOf.getD r c.table.roles.size < wit.order.size := by omega
    have h2r := h2.2
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some] at h2r ⊢
    exact h2r
  rwa [hordEq] at this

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

/-- Headline theorem: any `RoleAuto` returned by `buildCertifiedRoleAuto` is both
    complete (`RoleAutoCert`) and semantically sound (`RoleAutoSound`). -/
theorem buildCertifiedRoleAuto_sound {p : Problem} (c : CoreTBox p) {auto : RoleAuto}
    (h : buildCertifiedRoleAuto c c.index = some auto) :
    RoleAutoCert c auto ∧ RoleAutoSound c auto := by
  unfold buildCertifiedRoleAuto at h
  split at h
  · cases h
  · cases hbw : RoleAuto.buildWithWitness c c.index with
    | none => rw [hbw] at h; cases h
    | some aw =>
      rcases aw with ⟨auto', wit'⟩
      rw [hbw] at h
      dsimp only at h
      by_cases hcert : (certifyRoleAuto c auto' && certifyRoleAutoSound c c.index auto' wit') = true
      · rw [ite_eq_left hcert] at h
        cases h
        obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hcert
        exact ⟨certifyRoleAuto_sound c auto hc1, certifyRoleAutoSound_sound c auto wit' hc2⟩
      · rw [ite_eq_right hcert] at h
        cases h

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
