import Sabrina.OWL2.FastCB.LocalCompletion
import Sabrina.OWL2.FastCB.GraphSaturation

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

namespace Sabrina.OWL2.FastCB

open Sabrina.OWL2

/-- A checked completion graph of `mod`. -/
structure CompletionCache (mod : Ontology) where
  model : CBCanonicalModel
  /-- Root node per named class, and per-role witness copies under `roleWitnessKey`. -/
  witnesses : Std.HashMap IRI Nat
  /-- Named subsumptions derived by the checked saturation. -/
  subs : List (IRI × IRI)
  checked : checkCBCanonicalModel mod model 1 = true

namespace CompletionCache

/-- Saturate `mod`, build the per-role completion graph, repair it if needed, and keep it only
    when the model checker accepts it. -/
def build (mod : Ontology) : Option (CompletionCache mod) :=
  let norm := extractHornSHIQ mod
  let nC := norm.table.classes.size
  let cert := saturateHornSHI norm (max 4096 (nC * 2)) 10 (max 32768 (nC * 16))
  if !checkCBSound norm cert 1 then none else
  let subs := extractNamedSubs norm cert
  let (m0, w0) := buildCBCanonicalModel mod norm cert (backSensitiveRoles mod)
  let (m, w) := if mod.all (checkCBAxiom m0) then (m0, w0)
    else repairCBCanonicalModel mod subs m0 w0
  if h : checkCBCanonicalModel mod m 1 = true then some ⟨m, w, subs, h⟩ else none

variable {mod : Ontology}

/-- The node reused for `∃r.y`: the copy kept for `r` when there is one, else `y`'s root. -/
def witness (c : CompletionCache mod) (y : IRI) (r : IRI × Bool) : Option Nat :=
  witnessFor c.witnesses y r

/-- The cached tableau on `a` alone (`cachedClassCheck`). -/
def classCheck (c : CompletionCache mod) (a : IRI) (fuel : Nat := 400) : CachedPairOutcome :=
  cachedClassCheck mod c.model c.witnesses c.subs a 1 fuel

/-- The cached tableau on `a ⊓ ¬b₁ ⊓ … ⊓ ¬bₙ` (`cachedMultiCheck`). -/
def multiCheck (c : CompletionCache mod) (a : IRI) (bs : List IRI) (fuel : Nat := 400) :
    CachedPairOutcome :=
  cachedMultiCheck mod c.model c.witnesses c.subs a bs 1 fuel

/-- The cached tableau on `a ⊓ ¬b` (`cachedPairCheck`). -/
def pairCheck (c : CompletionCache mod) (a b : IRI) (fuel : Nat := 400)
    (countMax : Bool := true) : CachedPairOutcome :=
  cachedPairCheck mod c.model c.witnesses c.subs a b 1 [0] fuel countMax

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

/-- A model under construction: the cache's nodes plus fresh ones. -/
private structure Ext where
  nc : Array (Std.HashSet IRI)
  edges : Array (IRI × Nat × Nat)

/-- Clone node `w` of `m` into `e`: same classes, same edges in both directions. The clone
    satisfies whatever `w` satisfies except counting restrictions at `w`'s neighbours. -/
private def Ext.clone (e : Ext) (m : CBCanonicalModel) (w : Nat) : Ext × Nat := Id.run do
  let v := e.nc.size
  let mut edges := e.edges
  for (q, x, y) in m.edgeList do
    if x == w then edges := edges.push (q, v, if y == w then v else y)
    else if y == w then edges := edges.push (q, x, v)
  return ({ nc := e.nc.push (m.nodeClasses.getD w {}), edges }, v)

/-- Merge `a`'s pseudo-model into the cache: a fresh node with `a`, its saturated
    superclasses, and an edge to the cached witness of every told existential of those
    classes (`n` distinct witnesses for `≥n r.Y` and `=n r.Y`, cloned from the cached one).
    Returns the extension and the fresh node, or `none` when a filler has no cached witness. -/
private def mergeNode (c : CompletionCache mod) (a : IRI)
    (labels : List SROIQD.Concept := []) : Option (Ext × Nat) := Id.run do
  let m := c.model
  let told := toldOf mod
  let x := m.numNodes
  let mut cls : Std.HashSet IRI := ({} : Std.HashSet IRI).insert a
  for (p, q) in c.subs do
    if p == a then cls := cls.insert q
  for label in labels do
    if let .lit name true := label then cls := cls.insert name
  let mut e : Ext := { nc := m.nodeClasses.push cls, edges := m.edgeList }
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
  for ((r, inv, y), n) in required.toList do
    let some w := c.witness y (r, inv) | return none
    let role : ObjectProperty := if inv then .inverse r else .named r
    e := { e with edges := e.edges.push (edgeFor role x w) }
    for _ in [1:n] do
      let (e', v) := e.clone m w
      e := { e' with edges := e'.edges.push (edgeFor role x v) }
  return some (e, x)

/-- Close an extension (role axioms, then definitions and inclusions that fire at fresh
    nodes), check it, and return the classes of `x` when it holds `a` and lacks one of `bs`.
    One pass of the untrusted repair is tried when the first check fails. -/
private def accept (c : CompletionCache mod) (e : Ext) (x : Nat) (a : IRI) (bs : List IRI)
    (numWorkers : Nat) : Option (List IRI) :=
  let base := c.model.numNodes
  let g0 := mkCBModel e.nc (closeRoleEdges mod e.edges c.model.edgeList.size)
  let g := closeForestInclusions mod c.subs g0 c.witnesses base
  let ok := fun (g : CBCanonicalModel) =>
    let cls := g.nodeClasses.getD x {}
    if cls.contains a && (bs.isEmpty || bs.any (!cls.contains ·)) &&
        checkCBCanonicalModel mod g numWorkers then some cls.toList else none
  match ok g with
  | some cls => some cls
  | none => ok (repairCBCanonicalModel mod c.subs g c.witnesses).1

/-- Pseudo-model merging for `a ⊑ b₁, …, a ⊑ bₙ`: a checked model with an `a`-node lacking at
    least one `bᵢ`, built without search. The node's classes refute every `bᵢ` they miss. -/
def mergeRefute (c : CompletionCache mod) (a : IRI) (bs : List IRI) (numWorkers : Nat := 1)
    (labels : List SROIQD.Concept := []) :
    Option (List IRI) := do
  let (e, x) ← mergeNode c a labels
  accept c e x a bs numWorkers

/-- Complete one class's merged graph, keeping shared witnesses fixed. This
    proposal is independent of the right-hand classes under consideration. -/
def saturatedClassModel (c : CompletionCache mod) (a : IRI)
    (labels : List SROIQD.Concept) (workers : Nat := 1) : Option (List IRI) := do
  let (e, x) ← mergeNode c a labels
  let g := mkCBModel e.nc (closeRoleEdges mod e.edges c.model.edgeList.size)
  let m ← GraphSaturation.complete mod g c.model.numNodes workers
  if m.val.hasCls a x then some (thing :: (m.val.nodeClasses.getD x {}).toList) else none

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
def atMostRefute (c : CompletionCache mod) (a b : IRI) (numWorkers : Nat := 1) :
    Option (List IRI) := do
  let (e0, x) ← mergeNode c a
  let told := toldOf mod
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
    let g := mkCBModel e0.nc (closeRoleEdges mod e0.edges c.model.edgeList.size)
    let succ := if ro.2 then g.inNeighbors ro.1 x else g.outNeighbors ro.1 x
    let k := (succ.filter fun v => (g.nodeClasses.getD v {}).contains y).size
    let mut e := e0
    for _ in [0:n + 1 - k] do
      let (e', v) := e.clone c.model w
      e := { e' with edges := e'.edges.push (edgeFor r x v) }
    if let some cls := accept c e x a [b] numWorkers then return cls
  none

end CompletionCache

end Sabrina.OWL2.FastCB
