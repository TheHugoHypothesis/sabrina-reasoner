import Sabrina.OWL2.Preprocess.Interned

/-! # Per-Role Regular-Chain Automaton (`RoleAuto`, architecture v2, V4.2)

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

private def spliceLocalDFA (dfa : LocalDFA) (src dst : Nat)
    (eps : Array (Array Nat)) (trans : Array (Array (Nat × Nat))) :
    Array (Array Nat) × Array (Array (Nat × Nat)) := Id.run do
  let base := eps.size
  let mut eps := eps
  let mut trans := trans
  for _ in [0:dfa.numStates] do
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
  return (eps, trans)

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
    (maxStates : Nat := 512) : Option LocalDFA := Id.run do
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
  return some (minimizeLocalDFA sets.size nullArr dTrans)

/-- Build a Moore-minimized per-role DFA for a regular role hierarchy.
    Returns `none` if the role hierarchy is non-regular or exceeds the state cap. -/
def RoleAuto.build {p : Problem} (c : CoreTBox p) (ix : CoreTBox.Index) : Option RoleAuto := Id.run do
  let t := c.table
  let nRoles := t.roles.size
  if nRoles == 0 then
    return some { numStates := 0, init := #[], nullable := #[], step := #[], stepList := #[] }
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
  let mut dfas : Array (Option LocalDFA) := Array.replicate nRoles none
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
      continue
    let mut eps : Array (Array Nat) := #[#[], #[]]
    let mut trans : Array (Array (Nat × Nat)) := #[#[], #[]]
    -- 1. Direct subroles as single-letter transitions `0 →[a] 1`.
    for a in sub.getD r #[] do
      trans := trans.modify 0 (·.push (a, 1))
    -- 2. Strictly smaller subroles' DFAs.
    for s in sub.getD r #[] do
      if !isSame s r then
        if let some dfaS := dfas.getD s none then
          (eps, trans) := spliceLocalDFA dfaS 0 1 eps trans
    -- 3. Chains whose head is equivalent to `r`.
    for (word, h) in normChains do
      if isSame h r then
        if word.size == 2 && isSame word[0]! r && isSame word[1]! r then
          eps := eps.modify 1 (·.push 0)
        else if isSame word[0]! r then
          -- Left-recursive: splice `word[1..]` from `1` back to `1`.
          let mut cur := 1
          for i in [1:word.size] do
            let nxt ← if i + 1 == word.size then pure 1
              else
                let id := eps.size
                eps := eps.push #[]
                trans := trans.push #[]
                pure id
            let some dfaB := dfas.getD word[i]! none | return none
            (eps, trans) := spliceLocalDFA dfaB cur nxt eps trans
            cur := nxt
        else if isSame word[word.size - 1]! r then
          -- Right-recursive: splice `word[0..m-2]` from `0` back to `0`.
          let mut cur := 0
          for i in [0:word.size - 1] do
            let nxt ← if i + 2 == word.size then pure 0
              else
                let id := eps.size
                eps := eps.push #[]
                trans := trans.push #[]
                pure id
            let some dfaB := dfas.getD word[i]! none | return none
            (eps, trans) := spliceLocalDFA dfaB cur nxt eps trans
            cur := nxt
        else
          -- Plain acyclic: splice `word` from `0` to `1`.
          let mut cur := 0
          for i in [0:word.size] do
            let nxt ← if i + 1 == word.size then pure 1
              else
                let id := eps.size
                eps := eps.push #[]
                trans := trans.push #[]
                pure id
            let some dfaB := dfas.getD word[i]! none | return none
            (eps, trans) := spliceLocalDFA dfaB cur nxt eps trans
            cur := nxt
    let some dfaR := determinizeAndMinimize eps trans 0 1 | return none
    dfas := dfas.set! r (some dfaR)
  -- Pack all per-role DFAs into one flat `RoleAuto`.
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
      let shifted := rawRow.map fun (a, q2) => (a, base + q2)
      let mut m : Std.HashMap Nat Nat := {}
      for (a, q2) in shifted do
        m := m.insert a q2
      step := step.push m
      stepList := stepList.push shifted
  return some { numStates := nullable.size, init, nullable, step, stepList }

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
    m.toList.all (fun (a, q') => arr.contains (a, q') && q' < auto.numStates) &&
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
    have h1 := List.all_eq_true.mp hqOk.1 (a, q') hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h1.1), h1.2⟩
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
    ∀ (i : Nat) (hi : i < body.size) (qc qt : Nat) (u : List Nat) (ws : List (List Nat)),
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

end Sabrina.OWL2.SatGraph
