import Sabrina.Engines.CompletionGraph.LocalCompletion
import Sabrina.Engines.CompletionGraph.GraphSaturation

/-!
# Completion-graph cache

A checked model of a module, built once from its consequence-based saturation and reused by
every query on that module. The cache keeps a root node per named class and, for roles whose
converse can fire a definition (`backSensitiveRoles`), a separate witness node per incoming
role, as consequence-based reasoners keep one context per class and incoming role. A shared
witness reached along two such roles would close into a cycle that no tree model has.

The cache carries the proof that `checkCBCanonicalModel` accepted its model. Queries extend
that model and are answered only when the extension passes the same check:

* `mergeRefute`: pseudo-model merging. A fresh node gets the certain classes of `a` (its
  saturated superclasses) and edges to the cached witnesses of their told existentials, so
  `a`'s pseudo-model is merged with the cache and `¬b` holds unless something forces `b`.
  No search runs; a clash (the check fails or `b` is forced) leaves the pair to the tableau.
* `atMostRefute`: the qualified at-most rule. For `b ≡ D ⊓ ≤n r.Y` (or `=n r.Y`), the merged
  node gets extra `r`-successors cloned from the cached witness of `Y` until it has `n + 1`,
  which refutes `a ⊑ b` when the check accepts the result. Minimal models never contain these
  successors, so saturation and canonical models cannot find such countermodels.
* `classCheck`, `multiCheck`, `pairCheck`: the cached tableau (`LocalCompletion`), with
  witnesses reused through the cache.
-/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2

/-- Told right-hand sides of named classes: `X ⊑ rhs` and `X ≡ rhs`. -/
private def toldOf (o : Ontology) : Std.HashMap IRI (Array ClassExpr) := Id.run do
  let mut out : Std.HashMap IRI (Array ClassExpr) := {}
  for ax in o do
    match ax with
    | .subClassOf (.named x) rhs => out := out.alter x (fun v => some ((v.getD #[]).push rhs))
    | .equivalentClasses [.named x, rhs] | .equivalentClasses [rhs, .named x] =>
      out := out.alter x (fun v => some ((v.getD #[]).push rhs))
    | _ => pure ()
  return out

/-- A checked completion graph of `mod`. -/
structure CompletionCache (mod : Ontology) where
  model : CBCanonicalModel
  /-- Root node per named class, and per-role witness copies under `roleWitnessKey`. -/
  witnesses : Std.HashMap IRI Nat
  /-- Named subsumptions derived by the checked saturation. -/
  subs : List (IRI × IRI)
  checked : checkCBCanonicalModel mod model 1 = true
  queryIndex : CachedQueryIndex mod := {}
  backIndex : Thunk (Option BackIndex) := Thunk.mk fun _ => queryIndex.back model witnesses
  forestIndex : Thunk ForestClosureIndex := Thunk.mk fun _ => ForestClosureIndex.build mod subs
  told : Thunk (Std.HashMap IRI (Array ClassExpr)) := Thunk.mk fun _ => toldOf mod
  /-- Per-ontology data for incremental checks, validated once. -/
  extPrep : Thunk (Option (ExtPrep mod)) := Thunk.mk fun _ => ExtPrep.build mod

namespace CompletionCache

/-- Saturate `mod`, build the per-role completion graph, repair it if needed, and keep it only
    when the model checker accepts it. -/
def build (mod : Ontology) (workers : Nat := 1) : Option (CompletionCache mod) :=
  let norm := extractHornSHIQ mod
  let nC := norm.table.classes.size
  let cert := saturateHornSHI norm (max 4096 (nC * 2)) 10 (max 32768 (nC * 16))
  if !checkCBSound norm cert 1 then none else
  let subs := extractNamedSubs norm cert
  let (m0, w0) := buildCBCanonicalModel mod norm cert (backSensitiveRoles mod)
  let (m, w) := if mod.all (checkCBAxiom m0) then (m0, w0)
    else repairCBCanonicalModel mod subs m0 w0
  if h : checkCBCanonicalModel mod m workers = true then
    some { model := m, witnesses := w, subs,
           checked := (checkCBCanonicalModel_workers_eq mod m workers) ▸ h }
  else none

/-- The result does not depend on the number of checking workers. -/
theorem build_workers_eq (mod : Ontology) (workers : Nat) : build mod workers = build mod 1 := by
  unfold build
  simp only [checkCBCanonicalModel_workers_eq]

/-- The global completion graph of `o` as the cache of a module `mod ⊆ o`: the same model and
    witnesses, its check transported (`checkCBCanonicalModel_subset`), and the module's own
    query, closure and incremental-check data built lazily. -/
def restrict {o : Ontology} (c : CompletionCache o) (mod : Ontology) (hsub : ∀ ax ∈ mod, ax ∈ o) :
    CompletionCache mod :=
  { model := c.model, witnesses := c.witnesses, subs := c.subs,
    checked := checkCBCanonicalModel_subset c.checked hsub }

variable {mod : Ontology}

/-- The node reused for `∃r.y`: the copy kept for `r` when there is one, else `y`'s root. -/
def witness (c : CompletionCache mod) (y : IRI) (r : IRI × Bool) : Option Nat :=
  witnessFor c.witnesses y r

/-- The cached tableau on `a` alone (`cachedClassCheck`). -/
def classCheck (c : CompletionCache mod) (a : IRI) (fuel : Nat := 400) : CachedPairOutcome mod :=
  c.queryIndex.check c.model c.witnesses c.subs a [] 1 [0] fuel (forest := c.forestIndex) (back := c.backIndex)
    (base? := some ⟨c.checked⟩) (prep? := c.extPrep.get)

/-- The cached tableau on `a ⊓ ¬b₁ ⊓ … ⊓ ¬bₙ` (`cachedMultiCheck`). -/
def multiCheck (c : CompletionCache mod) (a : IRI) (bs : List IRI) (fuel : Nat := 400) :
    CachedPairOutcome mod :=
  if bs.length < 2 then .unknown
  else c.queryIndex.check c.model c.witnesses c.subs a bs 1 [0] fuel (forest := c.forestIndex) (back := c.backIndex)
    (base? := some ⟨c.checked⟩) (prep? := c.extPrep.get)

/-- The cached tableau on `a ⊓ ¬b` (`cachedPairCheck`). -/
def pairCheck (c : CompletionCache mod) (a b : IRI) (fuel : Nat := 400)
    (countMax : Bool := true) : CachedPairOutcome mod :=
  c.queryIndex.check c.model c.witnesses c.subs a [b] 1 [0] fuel countMax c.forestIndex c.backIndex
    (some ⟨c.checked⟩) c.extPrep.get

private partial def conjuncts : ClassExpr → List ClassExpr
  | .intersection l r => conjuncts l ++ conjuncts r
  | e => [e]

private def ori : ObjectProperty → IRI × Bool
  | .named q => (q, false)
  | .inverse q => (q, true)

private def edgeFor (r : ObjectProperty) (u v : Nat) : IRI × Nat × Nat :=
  match r with
  | .named q => (q, u, v)
  | .inverse q => (q, v, u)

/-- A model under construction: the cache's nodes plus fresh ones. -/
private structure Ext where
  nc : Array (Std.HashSet IRI)
  edges : Array (IRI × Nat × Nat)

/-- Clone node `w` of `m` into `e`: same classes, same edges in both directions. The clone
    satisfies whatever `w` satisfies except counting restrictions at `w`'s neighbours. -/
private def Ext.clone (e : Ext) (m : CBCanonicalModel) (w : Nat) : Ext × Nat := Id.run do
  let v := e.nc.size
  let mut edges := e.edges
  for (q, ys) in (m.outAdj.getD w {}).toList do
    for y in ys do edges := edges.push (q, v, if y == w then v else y)
  for (q, xs) in (m.inAdj.getD w {}).toList do
    for x in xs do
      if x != w then edges := edges.push (q, x, v)
  return ({ nc := e.nc.push (m.nodeClasses.getD w {}), edges }, v)

/-- Told existential requirements `(role, inverse?, filler) ↦ count` of a set of classes. -/
private def requirementsOf (c : CompletionCache mod) (cls : Std.HashSet IRI) :
    Std.HashMap (IRI × Bool × IRI) Nat := Id.run do
  let told := c.told.get
  let mut required : Std.HashMap (IRI × Bool × IRI) Nat := {}
  for z in cls.toList do
    for rhs in told.getD z #[] do
      for d in conjuncts rhs do
        let (r, y, n) := match d with
          | .objectSome r (.named y) => (r, y, 1)
          | .objectMin n r (.named y) | .objectExact n r (.named y) => (r, y, n)
          | _ => (.named "", "", 0)
        if n != 0 then
          required := required.alter ((ori r).1, (ori r).2, y) (fun old => some (max n (old.getD 0)))
  return required

/-- A class with its saturated superclasses: the labels saturation makes certain. -/
private def certainOf (c : CompletionCache mod) (y : IRI) : Std.HashSet IRI :=
  (c.forestIndex.get.superclasses.getD y #[]).foldl (·.insert ·) (({} : Std.HashSet IRI).insert y)

/-- Point `node`'s requirements at the shared cached witnesses (cloned for counts above one). -/
private def linkShared (c : CompletionCache mod) (e : Ext) (node : Nat)
    (required : Std.HashMap (IRI × Bool × IRI) Nat) : Option Ext := Id.run do
  let m := c.model
  let mut e := e
  for ((r, inv, y), n) in required.toList do
    let some w := c.witness y (r, inv) | return none
    let role : ObjectProperty := if inv then .inverse r else .named r
    e := { e with edges := e.edges.push (edgeFor role node w) }
    for _ in [1:n] do
      let (e', v) := e.clone m w
      e := { e' with edges := e'.edges.push (edgeFor role node v) }
  return some e

/-- Point `node`'s requirements into a private context graph: one fresh node per reached
    `(role, filler)` (`n` of them for counts), labelled only with the filler's certain classes
    and unfolded breadth-first to `maxDepth` (and at most `maxNodes` nodes); below that, the
    shared cached witnesses are used. A shared witness can carry classes that other contexts
    needed (added by repair), and definitions with existential left sides fire through them;
    private contexts start from saturation alone, as Konclude keeps one context per concept
    set. Untrusted: the checker decides. -/
private def linkPrivate (c : CompletionCache mod) (e : Ext) (node : Nat)
    (required : Std.HashMap (IRI × Bool × IRI) Nat) (maxDepth : Nat := 2)
    (maxNodes : Nat := 4000) : Option Ext := Id.run do
  let mut e := e
  let mut ctx : Std.HashMap (IRI × Bool × IRI) Nat := {}
  let mut queue : Array (Nat × Nat × Std.HashMap (IRI × Bool × IRI) Nat) := #[(node, 0, required)]
  let mut qi := 0
  let mut made := 0
  while qi < queue.size do
    let (u, depth, req) := queue[qi]!
    qi := qi + 1
    for ((r, inv, y), n) in req.toList do
      let role : ObjectProperty := if inv then .inverse r else .named r
      if depth + 1 > maxDepth || made + n > maxNodes then
        let some e' := linkShared c e u (({} : Std.HashMap (IRI × Bool × IRI) Nat).insert (r, inv, y) n)
          | return none
        e := e'
        continue
      if n == 1 then
        if let some v := ctx[(r, inv, y)]? then
          e := { e with edges := e.edges.push (edgeFor role u v) }
          continue
      let cls := certainOf c y
      for _ in [0:n] do
        let v := e.nc.size
        e := { nc := e.nc.push cls, edges := e.edges.push (edgeFor role u v) }
        made := made + 1
        if n == 1 then ctx := ctx.insert (r, inv, y) v
        queue := queue.push (v, depth + 1, requirementsOf c cls)
  return some e

/-- Merge `a`'s pseudo-model into the cache: a fresh node with `a`, its saturated
    superclasses, and an edge to the cached witness of every told existential of those
    classes (`n` distinct witnesses for `≥n r.Y` and `=n r.Y`, cloned from the cached one).
    Returns the extension and the fresh node, or `none` when a filler has no cached witness. -/
private def mergeNode (c : CompletionCache mod) (a : IRI)
    (labels : List SROIQD.Concept := []) (privateWitnesses : Bool := false) :
    Option (Ext × Nat) := Id.run do
  let m := c.model
  let told := c.told.get
  let x := m.numNodes
  let mut cls : Std.HashSet IRI := ({} : Std.HashSet IRI).insert a
  for (p, q) in c.subs do
    if p == a then cls := cls.insert q
  for label in labels do
    if let .lit name true := label then cls := cls.insert name
  let mut e : Ext := { nc := m.nodeClasses.push cls, edges := #[] }
  let mut required : Std.HashMap (IRI × Bool × IRI) Nat := {}
  for z in cls.toList do
    for rhs in told.getD z #[] do
      for d in conjuncts rhs do
        let (r, y, n) := match d with
          | .objectSome r (.named y) => (r, y, 1)
          | .objectMin n r (.named y) | .objectExact n r (.named y) => (r, y, n)
          | _ => (.named "", "", 0)
        if n != 0 then
          required := required.alter ((ori r).1, (ori r).2, y) (fun old => some (max n (old.getD 0)))
  for label in labels do
    let requirement := match label with
      | .some r (.lit y true) => some (r.1, r.2, y, 1)
      | .min n r (.lit y true) => some (r.1, r.2, y, n)
      | _ => none
    if let some (r, inv, y, n) := requirement then
      if n != 0 then
        required := required.alter (r, inv, y) (fun old => some (max n (old.getD 0)))
  -- One private level: deeper unfolding settled nothing more on the measured inputs.
  let linked := if privateWitnesses then linkPrivate c e x required 1
    else linkShared c e x required
  let some linkedExt := linked | return none
  return some (linkedExt, x)

private def closeExtension (c : CompletionCache mod) (e : Ext) : CBCanonicalModel :=
  extendCBModel c.model e.nc (c.queryIndex.roles.get.closeOver c.model e.edges) 0

/-- Replay the deterministic class seed and role closure for all checks of this class.
    The plain seed preserves the premises of the qualified at-most proposal. -/
structure ClassCompletion (c : CompletionCache mod) (a : IRI) where
  private mk ::
  private withLabels : Thunk (Option (CBCanonicalModel × Nat))
  private plain : Thunk (Option (Ext × Nat))
  private plainClosed : Thunk (Option CBCanonicalModel)
  /-- The class's node with private witnesses (see `linkPrivate`). -/
  private privateSeed : Thunk (Option (CBCanonicalModel × Nat))

def prepareClass (c : CompletionCache mod) (a : IRI) (labels : List SROIQD.Concept) :
    ClassCompletion c a :=
  let plain := Thunk.mk fun _ => mergeNode c a
  let plainClosed := Thunk.mk fun _ => plain.get.map fun (e, _) => closeExtension c e
  let withLabels := if labels.isEmpty then
      Thunk.mk fun _ => do
        let (_, x) ← plain.get
        let g ← plainClosed.get
        return (g, x)
    else
      Thunk.mk fun _ => (mergeNode c a labels).map fun (e, x) => (closeExtension c e, x)
  let privateSeed := Thunk.mk fun _ =>
    (mergeNode c a labels (privateWitnesses := true)).map fun (e, x) => (closeExtension c e, x)
  ⟨withLabels, plain, plainClosed, privateSeed⟩

/-- Close inclusions at fresh nodes. A root is kept only after the ontology checker accepts
    the model, either immediately or after one repair pass. -/
private def accept (c : CompletionCache mod) (g0 : CBCanonicalModel) (x : Nat) (a : IRI)
    (bs : List IRI) (numWorkers : Nat) : Option (CheckedCompletionRoot mod) :=
  let g := c.forestIndex.get.close c.queryIndex.roles.get g0 c.witnesses c.model.numNodes
  let ok := fun (g : CBCanonicalModel) =>
    let cls := g.nodeClasses.getD x {}
    if cls.contains a && (bs.isEmpty || bs.any (!cls.contains ·)) then
      -- Only the region of the cache that sees the extension is rechecked.
      CheckedCompletionRoot.accept? c.model g x numWorkers (some ⟨c.checked⟩) c.extPrep.get
    else none
  match ok g with
  | some root => some root
  | none =>
    -- Local repair of the fresh nodes against the checked cache; a global repair rebuilds
    -- the whole graph.
    match c.extPrep.get with
    | some prep =>
      match (GraphSaturation.completeExt prep c.model g c.model.numNodes).bind (ok ·.val) with
      | some root => some root
      | none => ok (repairCBCanonicalModel mod c.subs g c.witnesses).1
    | none => ok (repairCBCanonicalModel mod c.subs g c.witnesses).1

/-- Pseudo-model merging. The checked root refutes every candidate it lacks. -/
def ClassCompletion.mergeRefute {c : CompletionCache mod} {a : IRI}
    (seed : ClassCompletion c a) (bs : List IRI) (numWorkers : Nat := 1) :
    Option (CheckedCompletionRoot mod) := do
  let shared := do
    let (g, x) ← seed.withLabels.get
    accept c g x a bs numWorkers
  match shared with
  | some root => some root
  | none =>
    -- Shared witnesses may carry classes other contexts needed; retry with private ones.
    let (g, x) ← seed.privateSeed.get
    accept c g x a bs numWorkers

/-- Complete one class's merged graph, keeping shared witnesses fixed. -/
def ClassCompletion.saturatedModel {c : CompletionCache mod} {a : IRI}
    (seed : ClassCompletion c a) (workers : Nat := 1) : Option (CheckedCompletionRoot mod) := do
  let (g, x) ← seed.withLabels.get
  match c.extPrep.get with
  | some prep =>
    -- Incremental: each round is checked against the cache in proportion to the change.
    let m ← GraphSaturation.completeExt prep c.model g c.model.numNodes
    if hx : x < m.val.numNodes then
      if m.val.hasCls a x then
        some (CheckedCompletionRoot.ofExtension (workers := 1) (ix := prep.ix) x hx c.checked
          (checkCBExtension_of_prep prep m.property))
      else none
    else none
  | none =>
    let m ← GraphSaturation.complete mod g c.model.numNodes workers
    if hx : x < m.val.numNodes then
      if m.val.hasCls a x then some (CheckedCompletionRoot.ofChecked m.val x hx m.property)
      else none
    else none

/-- Qualified at-most restrictions `≤n r.Y` (from `≤n` or `=n`) in the definition of `b`. -/
private def definedAtMost (b : IRI) : List (Nat × ObjectProperty × IRI) :=
  mod.foldl (init := []) fun acc ax =>
    match ax with
    | .equivalentClasses [.named x, rhs] | .equivalentClasses [rhs, .named x] =>
      if x != b then acc else
      (conjuncts rhs).foldl (init := acc) fun acc d =>
        match d with
        | .objectMax n r (.named y) | .objectExact n r (.named y) => (n, r, y) :: acc
        | _ => acc
    | _ => acc

/-- The qualified at-most rule: refute `a ⊑ b` for `b ≡ D ⊓ ≤n r.Y` (or `=n r.Y`) by giving
    the merged `a`-node `n + 1` successors along `r` in `Y`, the extra ones cloned from the
    cached witness of `Y`. Clones holding a filler of one of `a`'s own at-most restrictions
    along `r` are not used. Accepted only when the checked extension lacks `b` at the node. -/
def ClassCompletion.atMostRefute {c : CompletionCache mod} {a : IRI} (seed : ClassCompletion c a)
    (b : IRI) (numWorkers : Nat := 1) : Option (CheckedCompletionRoot mod) := do
  let (e0, x) ← seed.plain.get
  let told := c.told.get
  -- Fillers of `a`'s own at-most restrictions: clones must not count towards them.
  let mut ownMax : List (IRI × Bool × IRI) := []
  for (p, q) in (a, a) :: c.subs do
    if p != a then continue
    for rhs in told.getD q #[] do
      for d in conjuncts rhs do
        match d with
        | .objectMax _ r (.named z) | .objectExact _ r (.named z) =>
          ownMax := ((ori r).1, (ori r).2, z) :: ownMax
        | _ => pure ()
  for (n, r, y) in definedAtMost (mod := mod) b do
    let ro := ori r
    let some w := c.witness y ro | continue
    let wCls := c.model.nodeClasses.getD w {}
    if ownMax.any fun (q, inv, z) => q == ro.1 && inv == ro.2 && wCls.contains z then continue
    -- Successors of `x` along `r` already in `Y`.
    let some g := seed.plainClosed.get | continue
    let succ := if ro.2 then g.inNeighbors ro.1 x else g.outNeighbors ro.1 x
    let k := (succ.filter fun v => (g.nodeClasses.getD v {}).contains y).size
    let mut e := e0
    for _ in [0:n + 1 - k] do
      let (e', v) := e.clone c.model w
      e := { e' with edges := e'.edges.push (edgeFor r x v) }
    if let some root := accept c (closeExtension c e) x a [b] numWorkers then return root
  none

/-- Qualified at-least restrictions `≥n r.Y` with `n ≥ 2` (from `≥n` or `=n`) in the
    definition of `b`. -/
private def definedAtLeast (b : IRI) : List (Nat × ObjectProperty × IRI) :=
  mod.foldl (init := []) fun acc ax =>
    match ax with
    | .equivalentClasses [.named x, rhs] | .equivalentClasses [rhs, .named x] =>
      if x != b then acc else
      (conjuncts rhs).foldl (init := acc) fun acc d =>
        match d with
        | .objectMin n r (.named y) | .objectExact n r (.named y) =>
          if n ≥ 2 then (n, r, y) :: acc else acc
        | _ => acc
    | _ => acc

/-- The witness-merging rule: refute `a ⊑ b` for `b ≡ D ⊓ ≥n r.Y` (or `=n r.Y`, `n ≥ 2`) by
    merging the merged `a`-node's `r`-successors in `Y` into one node that carries all their
    classes and edges, so fewer than `n` remain. Minimal models keep one witness per
    existential, so distinct told existentials always count separately there (Uberon: a joint
    connecting two named bones that may be the same bone). Accepted only when the checked
    extension lacks `b` at the node. -/
def ClassCompletion.atLeastRefute {c : CompletionCache mod} {a : IRI} (seed : ClassCompletion c a)
    (b : IRI) (numWorkers : Nat := 1) : Option (CheckedCompletionRoot mod) := do
  let (e0, x) ← seed.plain.get
  let some g := seed.plainClosed.get | none
  let m := c.model
  let base := m.numNodes
  for (n, r, y) in definedAtLeast (mod := mod) b do
    let ro := ori r
    let succ := if ro.2 then g.inNeighbors ro.1 x else g.outNeighbors ro.1 x
    let ys := (succ.filter fun v => v != x && (g.nodeClasses.getD v {}).contains y).toList
    if ys.length < n then continue
    let members : Std.HashSet Nat := ys.foldl (·.insert ·) {}
    let v := e0.nc.size
    -- The merged node: all members' classes.
    let cls := ys.foldl (fun acc u => (g.nodeClasses.getD u {}).fold (·.insert ·) acc) {}
    let rename := fun (u : Nat) => if members.contains u then v else u
    let mut edges : Array (IRI × Nat × Nat) := #[]
    -- Fresh edges, with members renamed and the `x`–member edges along `r` dropped.
    for (q, s, t) in e0.edges do
      let along := q == ro.1 && ((!ro.2 && s == x && members.contains t) ||
        (ro.2 && t == x && members.contains s))
      if !along then edges := edges.push (q, rename s, rename t)
    -- Cached members contribute their adjacency, as clones do.
    for u in ys do
      if u < base then
        for (q, ts) in (m.outAdj.getD u {}).toList do
          for t in ts do edges := edges.push (q, v, rename t)
        for (q, ss) in (m.inAdj.getD u {}).toList do
          for s in ss do edges := edges.push (q, rename s, v)
    edges := edges.push (edgeFor r x v)
    let e : Ext := { nc := e0.nc.push cls, edges }
    if let some root := accept c (closeExtension c e) x a [b] numWorkers then return root
  none

def mergeRefute (c : CompletionCache mod) (a : IRI) (bs : List IRI) (numWorkers : Nat := 1)
    (labels : List SROIQD.Concept := []) : Option (List IRI) :=
  ((c.prepareClass a labels).mergeRefute bs numWorkers).map (·.labels)

def saturatedClassModel (c : CompletionCache mod) (a : IRI)
    (labels : List SROIQD.Concept) (workers : Nat := 1) : Option (List IRI) :=
  ((c.prepareClass a labels).saturatedModel workers).map (fun root => thing :: root.labels)

def atMostRefute (c : CompletionCache mod) (a b : IRI) (numWorkers : Nat := 1) :
    Option (List IRI) :=
  ((c.prepareClass a []).atMostRefute b numWorkers).map (·.labels)

def atLeastRefute (c : CompletionCache mod) (a b : IRI) (numWorkers : Nat := 1) :
    Option (List IRI) :=
  ((c.prepareClass a []).atLeastRefute b numWorkers).map (·.labels)

end CompletionCache

end Sabrina.OWL2.HornCB
