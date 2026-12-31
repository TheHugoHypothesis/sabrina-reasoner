import Sabrina.Engines.Saturation.Status.State
import Sabrina.Kernel.SaturationCompleteness.CertifyCore
import Sabrina.Kernel.SaturationCompleteness.TreeChains

/-! Role chains. An existential on the left of an axiom and a universal may both reach over several edges of the
graph; the role automaton tells which. -/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned

variable {p : Problem}

/-- A role automaton with its steps by role in both directions. Pairs of a node and a state are packed into one
number. -/
structure ChainAutomaton where
  auto : RoleAuto
  back : Array (Std.HashMap Nat (Array Nat))
  stride : Nat

namespace ChainAutomaton

def build (auto : RoleAuto) : ChainAutomaton where
  auto := auto
  back := buildAutoRevStepMap auto
  stride := max 1 auto.numStates

@[inline] def pack (m : ChainAutomaton) (u q : Nat) : Nat := u * m.stride + q

@[inline] def nodeOf (m : ChainAutomaton) (key : Nat) : Nat := key / m.stride

@[inline] def stateOf (m : ChainAutomaton) (key : Nat) : Nat := key % m.stride

@[inline] def start (m : ChainAutomaton) (r : Nat) : Nat := m.auto.init.getD r 0

@[inline] def accepts (m : ChainAutomaton) (q : Nat) : Bool := m.auto.nullable.getD q false

@[inline] def backFrom (m : ChainAutomaton) (q : Nat) : Std.HashMap Nat (Array Nat) := m.back.getD q {}

@[inline] def packD (m : ChainAutomaton) (u q : Nat) (d : Bool) : Nat :=
  u * (m.stride * 2) + (q * 2 + if d then 1 else 0)

@[inline] def nodeOfD (m : ChainAutomaton) (key : Nat) : Nat := key / (m.stride * 2)

@[inline] def qOfD (m : ChainAutomaton) (key : Nat) : Nat := (key % (m.stride * 2)) / 2

@[inline] def dOfD (key : Nat) : Bool := key % 2 == 1

/-- The steps by role, forwards. -/
def forward (m : ChainAutomaton) : Array (Std.HashMap Nat (Array Nat)) := Id.run do
  let mut fwd : Array (Std.HashMap Nat (Array Nat)) := Array.replicate m.auto.numStates {}
  for q in [0:m.auto.numStates] do
    for (a, q') in m.auto.stepList.getD q #[] do
      if q' < m.auto.numStates then
        fwd := fwd.modify q fun steps => steps.alter a fun o => some ((o.getD #[]).push q')
  return fwd

end ChainAutomaton

/-! ### Existentials on the left of axioms -/

/-- For pairs of a node and a state, the fillers that a path from there reaches. -/
private structure Witnessed where
  fillers : Std.HashMap Nat (Std.HashSet Nat) := {}
  queueKeys : Array Nat := #[]
  queueFillers : Array Nat := #[]

@[inline] private def Witnessed.add (w : Witnessed) (key f : Nat) : Witnessed :=
  if (w.fillers.getD key {}).contains f then w
  else { fillers := w.fillers.alter key fun old => some ((old.getD {}).insert f)
         queueKeys := w.queueKeys.push key, queueFillers := w.queueFillers.push f }

/-- Search backwards from the nodes with a filler `f`, starting in the states `endStates[f]`. -/
private def Witnessed.search (x : StatusCtx p) (acc : StatusAcc) (m : ChainAutomaton) (g : Collapsed)
    (endStates : Std.HashMap Nat (Array Nat)) : Witnessed := Id.run do
  let mut w : Witnessed := {}
  for u in [0:x.numNodes] do
    if !x.alive acc u then continue
    for f in x.labelList u do
      for q in endStates.getD f #[] do w := w.add (m.pack (g.of u) q) f
  let mut h := 0
  while h < w.queueKeys.size do
    let key := w.queueKeys[h]!
    let f := w.queueFillers[h]!
    h := h + 1
    let steps := m.backFrom (m.stateOf key)
    if steps.isEmpty then continue
    w := g.foldInto x (m.nodeOf key) w fun w a cu u =>
      if x.alive acc u then (steps.getD a #[]).foldl (init := w) fun w q => w.add (m.pack cu q) f else w
  return w

/-- Search backwards from the nodes with a filler `f`, starting in the states `endStates[f]`,
    under tree-exact 2-way `(Up | Down) + RT` transitions. -/
private def Witnessed.searchTree (x : StatusCtx p) (acc : StatusAcc) (m : ChainAutomaton)
    (g : Collapsed) (rt : Verification.RTTable)
    (endStates : Std.HashMap Nat (Array Nat)) : Witnessed := Id.run do
  let mut w : Witnessed := {}
  for u in [0:x.numNodes] do
    if !x.alive acc u then continue
    let cu := g.of u
    for f in x.labelList u do
      for q in endStates.getD f #[] do
        w := w.add (m.packD cu q false) f
        w := w.add (m.packD cu q true) f
  let mut h := 0
  while h < w.queueKeys.size do
    let key := w.queueKeys[h]!
    let f := w.queueFillers[h]!
    h := h + 1
    let u' := m.nodeOfD key
    let q' := m.qOfD key
    let d' := ChainAutomaton.dOfD key
    -- 1. Backward RoundTrip at `u'`
    for q in (rt.byDst.getD u' {}).getD q' #[] do
      w := w.add (m.packD u' q d') f
    let steps := m.backFrom q'
    if steps.isEmpty then continue
    -- 2. Backward CanonRevDownStep (`inn[m]`): only when `d' == !isNominal u'`
    if d' == !acc.isNominal u' then
      for mem in g.members.getD u' #[] do
        for (a, u) in x.inn mem do
          if x.alive acc u then
            let cu := g.of u
            for q in steps.getD a #[] do
              w := w.add (m.packD cu q false) f
              w := w.add (m.packD cu q true) f
    -- 3. Backward CanonRevUpStep (`out[u']`): only when `d' = false`
    if !d' then
      for e in x.out u' do
        if x.alive acc e.target then
          let cu := g.of e.target
          let a := x.inv e.role
          for q in steps.getD a #[] do
            w := w.add (m.packD cu q false) f
  return w

namespace StatusAcc

/-- Nodes with an edge into the filler of an existential `(k, role, filler)` that they lack. -/
private def checkDirectExists (acc : StatusAcc) (x : StatusCtx p) (exs : Array (Nat × Nat × Nat)) :
    StatusAcc := Id.run do
  let mut acc := acc
  if exs.isEmpty then return acc
  let mut byRole : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for (k, r, f) in exs do byRole := byRole.alter r fun o => some ((o.getD #[]).push (k, f))
  for v in [0:x.numNodes] do
    if !x.alive acc v then continue
    let lab := x.labels v
    for (ρ, u) in x.inn v do
      let uLab := x.labels u
      for r in x.sups (x.inv ρ) do
        for (k, f) in byRole.getD r #[] do
          acc := acc.markIf (!lab.contains k && uLab.contains f) v 6
  return acc

/-- As `checkDirectExists`, for paths that role chains compose. -/
private def checkChainedExists (acc : StatusAcc) (x : StatusCtx p) (m : ChainAutomaton)
    (exs : Array (Nat × Nat × Nat)) : StatusAcc := Id.run do
  let mut acc := acc
  if exs.isEmpty then return acc
  let mut fillersOf : Std.HashMap Nat (Array Nat) := {}
  let mut idsOf : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for (k, r, f) in exs do
    fillersOf := fillersOf.alter r fun o => some ((o.getD #[]).push f)
    idsOf := idsOf.alter (r, f) fun o => some ((o.getD #[]).push k)
  let mut rolesAt : Std.HashMap Nat (Array Nat) := {}
  let mut endStates : Std.HashMap Nat (Array Nat) := {}
  for (r, fs) in fillersOf do
    if r < x.c.table.roles.size then
      rolesAt := rolesAt.alter (m.start r) fun o => some ((o.getD #[]).push r)
      let ends := (autoReachableStates m.auto (m.start r)).filter m.accepts
      for f in fs do
        for q in ends do
          endStates := endStates.alter f fun o =>
            let qs := o.getD #[]
            some (if qs.contains q then qs else qs.push q)
  let g := Collapsed.build x acc
  let w := Witnessed.search x acc m g endStates
  for (key, fs) in w.fillers do
    let some roles := rolesAt[m.stateOf key]? | continue
    for v in g.members.getD (m.nodeOf key) #[] do
      if x.alive acc v then
        let lab := x.labels v
        for r in roles do
          for f in fs do
            acc := acc.markIf ((idsOf.getD (r, f) #[]).any (!lab.contains ·)) v 6
  return acc

/-- As `checkChainedExists`, using tree-exact 2-way `(Up | Down) + RT` transitions. -/
private def checkChainedExistsTree (acc : StatusAcc) (x : StatusCtx p) (m : ChainAutomaton)
    (rt : Verification.RTTable) (exs : Array (Nat × Nat × Nat)) : StatusAcc := Id.run do
  let mut acc := acc
  if exs.isEmpty then return acc
  let mut fillersOf : Std.HashMap Nat (Array Nat) := {}
  let mut idsOf : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for (k, r, f) in exs do
    fillersOf := fillersOf.alter r fun o => some ((o.getD #[]).push f)
    idsOf := idsOf.alter (r, f) fun o => some ((o.getD #[]).push k)
  let mut rolesAt : Std.HashMap Nat (Array Nat) := {}
  let mut endStates : Std.HashMap Nat (Array Nat) := {}
  for (r, fs) in fillersOf do
    if r < x.c.table.roles.size then
      rolesAt := rolesAt.alter (m.start r) fun o => some ((o.getD #[]).push r)
      let ends := (autoReachableStates m.auto (m.start r)).filter m.accepts
      for f in fs do
        for q in ends do
          endStates := endStates.alter f fun o =>
            let qs := o.getD #[]
            some (if qs.contains q then qs else qs.push q)
  let g := Collapsed.build x acc
  let w := Witnessed.searchTree x acc m g rt endStates
  let mut hitRF : Std.HashMap (Nat × Nat) Nat := {}
  for (key, fs) in w.fillers do
    if ChainAutomaton.dOfD key then continue
    let some roles := rolesAt[m.qOfD key]? | continue
    for v in g.members.getD (m.nodeOfD key) #[] do
      if x.alive acc v then
        let lab := x.labels v
        for r in roles do
          for f in fs do
            if (idsOf.getD (r, f) #[]).any (!lab.contains ·) then
              acc := acc.mark v 6
              hitRF := hitRF.alter (r, f) fun o => some (o.getD 0 + 1)
  return Observability.emit "chains.exist_tree" (fun _ =>
    let top := (hitRF.toArray.qsort (fun a b => a.2 > b.2)).toList.take 8
    let s := String.intercalate "; " (top.map fun ((r, f), cnt) =>
      s!"{cnt}x({reprStr (x.c.role r)},{reprStr (x.c.concept f)})")
    [("r6_now", .nat (acc.why.getD 6 0)), ("top", .str s)]) (fun _ => acc)

/-- The existentials on the left of axioms that nodes may satisfy without having them as labels. -/
def checkAntecedentExists (acc : StatusAcc) (x : StatusCtx p) (m : ChainAutomaton)
    (antecedents : Array (Nat × Nat)) (rt? : Option Verification.RTTable := none) : StatusAcc :=
  let exs := antecedents.filterMap fun (k, r) => match x.node k with
    | .some _ f | .min 1 _ f => some (k, r, f)
    | _ => none
  let (chained, direct) := exs.partition fun (_, r, _) => x.chained.contains r
  let toldMap := x.c.tbox.foldl (init := ({} : Std.HashMap Nat (Array Nat))) fun m e =>
    m.alter e.1 fun o => some ((o.getD #[]).push e.2)
  let inner := Verification.innerParts x.c.table (Verification.posSubtermSet x.c)
  let direct := direct.flatMap fun (k, r, f) => (Verification.existNeeds toldMap inner {} r k).map (·, r, f)
  let acc1 := acc.checkDirectExists x direct
  match rt? with
  | some rt => acc1.checkChainedExistsTree x m rt chained
  | none => acc1.checkChainedExists x m chained

end StatusAcc

/-! ### Universals -/

/-- The collapsed graph with indexes for following paths forwards. -/
private structure PathGraph where
  g : Collapsed
  /-- The live nodes that an edge of a role leads to, and the roles that lead to a node. -/
  reachedBy : Array (Array Nat)
  rolesInto : Array (Array Nat)
  /-- The edges `(a, w, u)` out of a node, as `Collapsed.foldInto` gives them. -/
  succ : Array (Array (Nat × Nat × Nat))
  forward : Array (Std.HashMap Nat (Array Nat))

private def PathGraph.build (x : StatusCtx p) (acc : StatusAcc) (m : ChainAutomaton) : PathGraph := Id.run do
  let n := x.numNodes
  let numRoles := x.c.table.roles.size
  let g := Collapsed.build x acc
  let mut reachedBy : Array (Array Nat) := Array.replicate numRoles #[]
  let mut rolesInto : Array (Array Nat) := Array.replicate n #[]
  let mut succ : Array (Array (Nat × Nat × Nat)) := Array.replicate n #[]
  for w in [0:n] do
    if g.of w != w then continue
    succ := g.foldInto x w succ fun succ a cu u => succ.modify cu (·.push (a, w, u))
    if x.alive acc w then
      let roles := g.foldInto x w ({} : Std.HashSet Nat) fun roles a _ u =>
        if a < numRoles && x.alive acc u then roles.insert a else roles
      for a in roles do
        reachedBy := reachedBy.modify a (·.push w)
        rolesInto := rolesInto.modify w (·.push a)
  return { g, reachedBy, rolesInto, succ, forward := m.forward }

/-- The pairs of a node and a state that paths from some roots reach, with their predecessors. -/
private structure Cone where
  index : Std.HashMap Nat Nat := {}
  keys : Array Nat := #[]
  preds : Array (Array Nat) := #[]

/-- The cone of `roots` from state `q₀`, if it has at most `cap` pairs. -/
private def Cone.build? (x : StatusCtx p) (acc : StatusAcc) (m : ChainAutomaton) (pg : PathGraph)
    (roots : Array Nat) (q₀ cap : Nat) : Option Cone := Id.run do
  if cap == 0 then return none
  let mut index : Std.HashMap Nat Nat := {}
  let mut keys : Array Nat := #[]
  let mut preds : Array (Array Nat) := #[]
  for v in roots do
    if x.alive acc v then
      let key := m.pack (pg.g.of v) q₀
      if !index.contains key then
        index := index.insert key keys.size
        keys := keys.push key
        preds := preds.push #[]
  let mut i := 0
  while i < keys.size && keys.size ≤ cap do
    let key := keys[i]!
    let steps := pg.forward.getD (m.stateOf key) {}
    if !steps.isEmpty then
      for (a, w, u) in pg.succ.getD (m.nodeOf key) #[] do
        if x.alive acc u then
          for q in steps.getD a #[] do
            let key' := m.pack w q
            match index[key']? with
            | some j => preds := preds.modify j (·.push i)
            | none =>
              index := index.insert key' keys.size
              keys := keys.push key'
              preds := preds.push #[i]
    i := i + 1
  return if keys.size > cap then none else some { index, keys, preds }

/-- The pairs of the cone from which a path reaches a node without `filler` in an accepting state. -/
private def Cone.bad (cone : Cone) (x : StatusCtx p) (acc : StatusAcc) (m : ChainAutomaton) (pg : PathGraph)
    (roots : Array Nat) (q₀ filler : Nat) : Array Bool := Id.run do
  let mut bad : Array Bool := Array.replicate cone.keys.size false
  let mut queue : Array Nat := #[]
  for j in [0:cone.keys.size] do
    let u := m.nodeOf cone.keys[j]!
    let q := m.stateOf cone.keys[j]!
    if m.accepts q && x.alive acc u && !(x.labels u).contains filler then
      let steps := m.backFrom q
      if (pg.rolesInto.getD u #[]).any (steps.contains ·) then
        bad := bad.set! j true
        queue := queue.push j
  if m.accepts q₀ then
    for v in roots do
      let w := pg.g.of v
      if x.alive acc v && !(x.labels w).contains filler then
        if let some j := cone.index[m.pack w q₀]? then
          if !bad.getD j true then
            bad := bad.set! j true
            queue := queue.push j
  let mut h := 0
  while h < queue.size do
    let j := queue[h]!
    h := h + 1
    for i in cone.preds.getD j #[] do
      if !bad.getD i true then
        bad := bad.set! i true
        queue := queue.push i
  return bad

/-- As `Cone.bad`, by a search over the whole graph. -/
private def badEverywhere (x : StatusCtx p) (acc : StatusAcc) (m : ChainAutomaton) (pg : PathGraph)
    (roots : Array Nat) (q₀ filler : Nat) : Std.HashSet Nat := Id.run do
  let add := fun (s : Std.HashSet Nat × Array Nat) (key : Nat) =>
    let (bad, queue) := s
    if bad.contains key then (bad, queue) else (bad.insert key, queue.push key)
  let mut s : Std.HashSet Nat × Array Nat := ({}, #[])
  if m.accepts q₀ then
    for v in roots do
      if x.alive acc v && !(x.labels (pg.g.of v)).contains filler then s := add s (m.pack (pg.g.of v) q₀)
  for q in autoReachableStates m.auto q₀ do
    if m.accepts q then
      for (a, _) in m.backFrom q do
        for u in pg.reachedBy.getD a #[] do
          if x.alive acc u && !(x.labels u).contains filler then s := add s (m.pack u q)
  let mut h := 0
  while h < s.2.size do
    let key := s.2[h]!
    h := h + 1
    let steps := m.backFrom (m.stateOf key)
    if steps.isEmpty then continue
    s := pg.g.foldInto x (m.nodeOf key) s fun s a cu u =>
      if x.alive acc u then (steps.getD a #[]).foldl (init := s) fun s q => add s (m.pack cu q) else s
  return s.1

/-- Tree-exact forward cone of `roots` from `(g.of v, q₀, false)` under `(Up | Down) + RT`,
    if it has at most `cap` states. -/
private def Cone.buildTree? (x : StatusCtx p) (acc : StatusAcc) (m : ChainAutomaton)
    (g : Collapsed) (rt : Verification.RTTable) (fwd : Array (Std.HashMap Nat (Array Nat)))
    (roots : Array Nat) (q₀ cap : Nat) : Option Cone := Id.run do
  if cap == 0 then return none
  let mut index : Std.HashMap Nat Nat := {}
  let mut keys : Array Nat := #[]
  let mut preds : Array (Array Nat) := #[]
  for v in roots do
    if x.alive acc v then
      let key := m.packD (g.of v) q₀ false
      if !index.contains key then
        index := index.insert key keys.size
        keys := keys.push key
        preds := preds.push #[]
  let mut i := 0
  while i < keys.size && keys.size ≤ cap do
    let key := keys[i]!
    let u := m.nodeOfD key
    let q := m.qOfD key
    let d := ChainAutomaton.dOfD key
    -- 1. RoundTrip transitions at `u`
    for q' in (rt.bySrc.getD u {}).getD q #[] do
      let key' := m.packD u q' d
      match index[key']? with
      | some j => preds := preds.modify j (·.push i)
      | none =>
        index := index.insert key' keys.size
        keys := keys.push key'
        preds := preds.push #[i]
    let steps := fwd.getD q {}
    if !steps.isEmpty then
      -- 2. Downward edges (`out[u]`): sets `d' = !isNominal w`
      for e in x.out u do
        if x.alive acc e.target then
          let w := g.of e.target
          let d' := !acc.isNominal w
          for q' in steps.getD e.role #[] do
            let key' := m.packD w q' d'
            match index[key']? with
            | some j => preds := preds.modify j (·.push i)
            | none =>
              index := index.insert key' keys.size
              keys := keys.push key'
              preds := preds.push #[i]
      -- 3. Upward edges (`inn[mem]`): ONLY when `d = false`
      if !d then
        for mem in g.members.getD u #[] do
          for (ρ_in, u') in x.inn mem do
            if x.alive acc u' then
              let w := g.of u'
              let a := x.inv ρ_in
              for q' in steps.getD a #[] do
                let key' := m.packD w q' false
                match index[key']? with
                | some j => preds := preds.modify j (·.push i)
                | none =>
                  index := index.insert key' keys.size
                  keys := keys.push key'
                  preds := preds.push #[i]
    i := i + 1
  return if keys.size > cap then none else some { index, keys, preds }

/-- The pairs of the tree-exact cone from which a path reaches a node without `filler` in an
    accepting state. -/
private def Cone.badTree (cone : Cone) (x : StatusCtx p) (acc : StatusAcc) (m : ChainAutomaton)
    (filler : Nat) : Array Bool := Id.run do
  let mut bad : Array Bool := Array.replicate cone.keys.size false
  let mut queue : Array Nat := #[]
  for j in [0:cone.keys.size] do
    let key := cone.keys[j]!
    let u := m.nodeOfD key
    let q := m.qOfD key
    if m.accepts q && x.alive acc u && !(x.labels u).contains filler then
      bad := bad.set! j true
      queue := queue.push j
  let mut h := 0
  while h < queue.size do
    let j := queue[h]!
    h := h + 1
    for i in cone.preds.getD j #[] do
      if !bad.getD i true then
        bad := bad.set! i true
        queue := queue.push i
  return bad

/-- Tree-exact backward search over the whole graph for `(u, q, dir)` pairs that can reach a live
    node lacking `filler` in an accepting state of `q₀`. -/
private def badEverywhereTree (x : StatusCtx p) (acc : StatusAcc) (m : ChainAutomaton)
    (g : Collapsed) (rt : Verification.RTTable) (q₀ filler : Nat) : Std.HashSet Nat := Id.run do
  let add := fun (s : Std.HashSet Nat × Array Nat) (key : Nat) =>
    let (bad, queue) := s
    if bad.contains key then (bad, queue) else (bad.insert key, queue.push key)
  let mut s : Std.HashSet Nat × Array Nat := ({}, #[])
  let accStates := (autoReachableStates m.auto q₀).filter m.accepts
  if accStates.isEmpty then return {}
  for u in [0:x.numNodes] do
    if g.of u == u && x.alive acc u && !(x.labels u).contains filler then
      for q in accStates do
        s := add s (m.packD u q false)
        s := add s (m.packD u q true)
  let mut h := 0
  while h < s.2.size do
    let key := s.2[h]!
    h := h + 1
    let u' := m.nodeOfD key
    let q' := m.qOfD key
    let d' := ChainAutomaton.dOfD key
    -- 1. Backward RoundTrip at `u'`
    for q in (rt.byDst.getD u' {}).getD q' #[] do
      s := add s (m.packD u' q d')
    let steps := m.backFrom q'
    if steps.isEmpty then continue
    -- 2. Backward CanonRevDownStep (`inn[mem]`): only when `d' == !isNominal u'`
    if d' == !acc.isNominal u' then
      for mem in g.members.getD u' #[] do
        for (a, u) in x.inn mem do
          if x.alive acc u then
            let cu := g.of u
            for q in steps.getD a #[] do
              s := add s (m.packD cu q false)
              s := add s (m.packD cu q true)
    -- 3. Backward CanonRevUpStep (`out[u']`): only when `d' = false`
    if !d' then
      for e in x.out u' do
        if x.alive acc e.target then
          let cu := g.of e.target
          let a := x.inv e.role
          for q in steps.getD a #[] do
            s := add s (m.packD cu q false)
  return s.1

namespace StatusAcc

/-- Tree-exact variant of `checkChainUniversals` using `(Up | Down) + RT`. -/
def checkChainUniversalsTree (acc : StatusAcc) (x : StatusCtx p) (m : ChainAutomaton)
    (rt : Verification.RTTable) : StatusAcc := Id.run do
  let mut acc := acc
  let universals := acc.chainUniversals
  if universals.isEmpty then return acc
  let g := Collapsed.build x acc
  let fwd := m.forward
  let mut hitRG : Std.HashMap (Nat × Nat) Nat := {}
  for ((ρ, filler), roots) in universals do
    if ρ ≥ x.c.table.roles.size then continue
    let q₀ := m.start ρ
    let cap := if roots.size * 8 < x.numNodes then x.numNodes / 4 else 0
    match Cone.buildTree? x acc m g rt fwd roots q₀ cap with
    | some cone =>
      let bad := cone.badTree x acc m filler
      for v in roots do
        if x.alive acc v then
          if let some j := cone.index[m.packD (g.of v) q₀ false]? then
            if bad.getD j false then
              acc := acc.mark v 6
              hitRG := hitRG.alter (ρ, filler) fun o => some (o.getD 0 + 1)
    | none =>
      let bad := badEverywhereTree x acc m g rt q₀ filler
      for v in roots do
        if x.alive acc v && bad.contains (m.packD (g.of v) q₀ false) then
          acc := acc.mark v 6
          hitRG := hitRG.alter (ρ, filler) fun o => some (o.getD 0 + 1)
  return Observability.emit "chains.univ_tree" (fun _ =>
    let top := (hitRG.toArray.qsort (fun a b => a.2 > b.2)).toList.take 8
    let s := String.intercalate "; " (top.map fun ((ρ, f), cnt) =>
      s!"{cnt}x({reprStr (x.c.role ρ)},{reprStr (x.c.concept f)})")
    [("top", .str s)]) (fun _ => acc)

/-- The nodes with a universal over a chained role from which a path of that role leads to a node without its
filler. Following paths forwards pays off only for few such nodes. -/
def checkChainUniversals (acc : StatusAcc) (x : StatusCtx p) (m : ChainAutomaton) : StatusAcc := Id.run do
  let mut acc := acc
  let universals := acc.chainUniversals
  if universals.isEmpty then return acc
  let pg := PathGraph.build x acc m
  for ((ρ, filler), roots) in universals do
    if ρ ≥ x.c.table.roles.size then continue
    let q₀ := m.start ρ
    let cap := if roots.size * 8 < x.numNodes then x.numNodes / 4 else 0
    match Cone.build? x acc m pg roots q₀ cap with
    | some cone =>
      let bad := cone.bad x acc m pg roots q₀ filler
      for v in roots do
        if x.alive acc v then
          if let some j := cone.index[m.pack (pg.g.of v) q₀]? then acc := acc.markIf (bad.getD j false) v 6
    | none =>
      let bad := badEverywhere x acc m pg roots q₀ filler
      for v in roots do
        acc := acc.markIf (x.alive acc v && bad.contains (m.pack (pg.g.of v) q₀)) v 6
  return acc

/-- A coarse check of chains for when there is no automaton (a role hierarchy that is not regular). -/
def checkWithoutAutomaton (acc : StatusAcc) (x : StatusCtx p) (paths : PathConsequences)
    (antecedents : Array (Nat × Nat)) : StatusAcc := Id.run do
  let mut acc := acc
  let t := x.c.table
  let hasEdges := fun v => !(x.out v).isEmpty || !(x.inn v).isEmpty || !(x.loops v).isEmpty
  if !antecedents.isEmpty then
    let mut byRole : Std.HashMap Nat (Array Nat) := {}
    let toldMap := x.c.tbox.foldl (init := ({} : Std.HashMap Nat (Array Nat))) fun m e =>
      m.alter e.1 fun o => some ((o.getD #[]).push e.2)
    let inner := Verification.innerParts x.c.table (Verification.posSubtermSet x.c)
    for (k, r) in antecedents do
      let needs := if x.chained.contains r then #[k] else Verification.existNeeds toldMap inner {} r k
      byRole := byRole.alter r fun o => some (o.getD #[] ++ needs)
    let chained := antecedents.filterMap fun (k, r) => if x.chained.contains r then some k else none
    for v in [0:x.numNodes] do
      let lab := x.labels v
      let lacksOne := fun (ks : Array Nat) => ks.any (!lab.contains ·)
      acc := acc.markIf ((x.inn v).any (fun (ρ, _) =>
          (x.sups (x.inv ρ)).any fun r => lacksOne (byRole.getD r #[])) ||
        (lacksOne chained && hasEdges v)) v 6
  let composedChain := p.chains.any fun ch =>
    match t.lookupRole (ch.head, false), ch.body.mapM (t.lookupRole ·) with
    | some h, some w =>
      if w == [h, h] then
        p.chains.any fun ch' =>
          ch' != ch && match t.lookupRole (ch'.head, false) with
          | some h' => (x.sups h').contains h || (x.sups (x.inv h')).contains h
          | none => true
      else w.any x.chained.contains
    | _, _ => true
  for ((r, _), roots) in acc.chainUniversals do
    let bad := if composedChain then roots.filter hasEdges
      else paths.nonlocalRoots x.ix x.st acc.hasNominal r roots
    for v in bad do acc := acc.mark v 6
  return acc

/-- Existentials on the left of axioms, and universals over chained roles.
    When `treeExact = true`, uses tree-exact 2-way `(Up | Down) + RT` closure (falling back cleanly
    to collapsed closure if `RTTable` exceeds `rtPairCap`). -/
def checkChains (acc : StatusAcc) (x : StatusCtx p) (paths : PathConsequences)
    (treeExact : Bool := true) : StatusAcc :=
  let t := x.c.table
  let lefts := x.c.tbox.toList.map Prod.fst
  let antecedents := collectAntecedentExistentials t (lefts.length + 2 * t.nodes.size + 1) lefts {} #[]
  match paths.auto? with
  | some auto =>
    let m := ChainAutomaton.build auto
    if treeExact then
      let rt := Verification.buildRTTable x.c x.ix x.st acc.crit auto
      let rtPairs := rt.pairs.foldl (fun n s => n + s.size) 0
      Observability.emit "chains.rt" (fun _ =>
        [("overflowed", .bool rt.overflowed), ("pairs", .nat rtPairs),
         ("r6_before", .nat (acc.why.getD 6 0))]) fun _ =>
      if !rt.overflowed then
        let a1 := acc.checkAntecedentExists x m antecedents (some rt)
        let a2 := a1.checkChainUniversalsTree x m rt
        Observability.emit "chains.after_univ" (fun _ =>
          [("r6_after_exist", .nat (a1.why.getD 6 0)), ("r6_after_univ", .nat (a2.why.getD 6 0))]) (fun _ => a2)
      else
        (acc.checkAntecedentExists x m antecedents none).checkChainUniversals x m
    else
      (acc.checkAntecedentExists x m antecedents none).checkChainUniversals x m
  | none => acc.checkWithoutAutomaton x paths antecedents

end StatusAcc

end Sabrina.OWL2.SatGraph
