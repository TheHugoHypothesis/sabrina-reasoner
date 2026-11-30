import Sabrina.OWL2.Saturation.Horn.Canonical
import Sabrina.OWL2.Verification.IncrementalCheck

/-! Finite graph saturation for model proposals. The edge relation and shared
witnesses are fixed. Formula variables are class memberships of private nodes.
Only the full ontology model checker can turn a labeling into evidence. -/

namespace Sabrina.OWL2.FastCB.GraphSaturation

abbrev Atom := Nat × IRI
abbrev Labels := Std.HashMap Atom Bool

inductive Formula where
  | const (value : Bool)
  | atom (key : Atom)
  | neg (body : Formula)
  | count (min : Nat) (terms : List Formula)
  deriving Inhabited

private def all (terms : List Formula) : Formula := .count terms.length terms
private def imp (a b : Formula) : Formula := .count 1 [.neg a, b]

mutual
  /-- The lower endpoint counts certain operands and the upper endpoint counts
      possible operands. An unresolved interval contributes no model fact. -/
  def Formula.eval (labels : Labels) : Formula → Option Bool
    | .const b => some b
    | .atom p => labels[p]?
    | .neg f => (f.eval labels).map (! ·)
    | .count n fs =>
      let (lo, hi) := bounds labels fs
      if n ≤ lo then some true else if hi < n then some false else none

  def bounds (labels : Labels) : List Formula → Nat × Nat
    | [] => (0, 0)
    | f :: fs =>
      let (lo, hi) := bounds labels fs
      match f.eval labels with
      | some true => (lo + 1, hi + 1)
      | some false => (lo, hi)
      | none => (lo, hi + 1)
end

mutual
  /-- A lower bound at the possible count forces every possible operand. An
      upper bound at the certain count forces every unresolved operand false. -/
  private def force (labels : Labels) (wanted : Bool) (f : Formula) : Option Labels :=
    match f with
    | .const b => if b == wanted then some labels else none
    | .atom p =>
      match labels[p]? with
      | some b => if b == wanted then some labels else none
      | none => some (labels.insert p wanted)
    | .neg body => force labels (!wanted) body
    | .count n fs =>
      let (lo, hi) := bounds labels fs
      if wanted then
        if n ≤ lo then some labels else if hi < n then none
        else if hi == n then forceUnknown labels true fs else some labels
      else
        if hi < n then some labels else if n ≤ lo then none
        else if lo + 1 == n then forceUnknown labels false fs else some labels

  private def forceUnknown (labels : Labels) (wanted : Bool) (fs : List Formula) :
      Option Labels :=
    match fs with
    | [] => some labels
    | f :: rest =>
      match f.eval labels with
      | some _ => forceUnknown labels wanted rest
      | none => do
        let next ← force labels wanted f
        forceUnknown next wanted rest
end

mutual
  private def collect (f : Formula) (out : Std.HashSet Atom) : Std.HashSet Atom :=
    match f with
    | .const _ => out
    | .atom p => out.insert p
    | .neg body => collect body out
    | .count _ fs => collectAll fs out

  private def collectAll (fs : List Formula) (out : Std.HashSet Atom) : Std.HashSet Atom :=
    match fs with
    | [] => out
    | f :: rest => collectAll rest (collect f out)
end

private def propagate (fs : List Formula) : Nat → Labels → Option Labels
  | 0, labels => some labels
  | n + 1, labels => do
    let next ← fs.foldlM (fun s f => force s true f) labels
    if next.size == labels.size then some next else propagate fs n next

-- Complete the proposal with absent unknown labels, so unrelated possible
-- choices do not create branches. Only an actual violated constraint can branch.
private def solve (fs : List Formula) (keys : Std.HashSet Atom) : Nat → Labels → Option Labels
  | 0, _ => none
  | n + 1, labels => do
    let fixed ← propagate fs (keys.size + 1) labels
    let complete := keys.fold (fun acc p => if acc.contains p then acc else acc.insert p false) fixed
    match fs.find? (fun f => f.eval complete != some true) with
    | none => some complete
    | some f => do
      let key ← (collect f {}).toList.find? fun p => !fixed.contains p
      (solve fs keys n (fixed.insert key true)).orElse fun _ =>
        solve fs keys n (fixed.insert key false)

private def successors (m : CBCanonicalModel) (r : ObjectProperty) (x : Nat) : List Nat :=
  match m.neighbors? r x with
  | some ys => ys.toList
  | none => List.range m.numNodes

set_option linter.unusedVariables false in
private def groundExpr (m : CBCanonicalModel) (base : Nat) (x : Nat) :
    ClassExpr → Option Formula
  | .named p =>
    if x < base || p == thing || p == nothing then some (.const (m.hasCls p x))
    else some (.atom (x, p))
  | .complement a => (groundExpr m base x a).map .neg
  | .intersection a b => do
    let l ← groundExpr m base x a
    let r ← groundExpr m base x b
    return all [l, r]
  | .union a b => do
    let l ← groundExpr m base x a
    let r ← groundExpr m base x b
    return .count 1 [l, r]
  | .objectSelf r => some (.const (m.hasObjEdge r x x))
  | .objectSome r a => ((successors m r x).mapM fun y => groundExpr m base y a).map (.count 1)
  | .objectAll r a => ((successors m r x).mapM fun y => groundExpr m base y a).map all
  | .objectMin n r a => ((successors m r x).mapM fun y => groundExpr m base y a).map (.count n)
  | .objectMax n r a =>
    ((successors m r x).mapM fun y => groundExpr m base y a).map fun fs => .neg (.count (n + 1) fs)
  | .objectExact n r a =>
    ((successors m r x).mapM fun y => groundExpr m base y a).map fun fs =>
      all [.count n fs, .neg (.count (n + 1) fs)]
  | _ => none

private def disjoint : List Formula → List Formula
  | [] => []
  | a :: as => (as.map fun b => .neg (all [a, b])) ++ disjoint as

private def obligations (m : CBCanonicalModel) (base : Nat) (ax : Axiom) :
    Option (List Formula) :=
  let nodes := List.range m.numNodes
  let atNode := groundExpr m base
  match ax with
  | .subClassOf a b => nodes.mapM fun x => do
    let l ← atNode x a
    let r ← atNode x b
    return imp l r
  | .equivalentClasses cs => nodes.flatMapM fun x => do
    let terms ← cs.mapM (atNode x)
    return terms.flatMap fun a => terms.map (imp a)
  | .disjointClasses cs => nodes.flatMapM fun x => do
    let terms ← cs.mapM (atNode x)
    return disjoint terms
  | .disjointUnion c cs => nodes.flatMapM fun x => do
    let head ← atNode x (.named c)
    let terms ← cs.mapM (atNode x)
    let cover := Formula.count 1 terms
    return imp head cover :: imp cover head :: disjoint terms
  | .objectPropertyDomain r c =>
    (nodes.filter fun x => !(successors m r x).isEmpty).mapM (atNode · c)
  | .objectPropertyRange r c =>
    (nodes.filter fun x => !(successors m r.converse x).isEmpty).mapM (atNode · c)
  | _ => none

private def render (graph : CBCanonicalModel) (edges : Array (IRI × Nat × Nat))
    (base : Nat) (labels : Labels) : CBCanonicalModel := Id.run do
  let mut nc := graph.nodeClasses
  for x in [base:nc.size] do
    nc := nc.set! x {}
  for ((x, c), b) in labels.toList do
    if b then nc := nc.modify x (·.insert c)
  return mkCBModel nc edges

/-- Search the finite private labeling space, lazily adding whole axioms when
    the current labeling violates them. Limits come from the numbers of
    variables and axioms, with no query-specific budget. The returned model
    carries a proof that the full checker accepted it. -/
def complete (o : Ontology) (graph : CBCanonicalModel) (base : Nat) (workers : Nat := 1) :
    Option { m : CBCanonicalModel // checkCBCanonicalModel o m workers = true } := Id.run do
  let mut initial : Labels := {}
  for x in [base:graph.numNodes] do
    for c in graph.nodeClasses.getD x {} do
      initial := initial.insert (x, c) true
  let edges := graph.edgeList
  let mut todo := o
  let mut fs : List Formula := []
  let mut keys : Std.HashSet Atom := {}
  let mut candidate := graph
  for _ in [:o.length + 1] do
    if h : checkCBCanonicalModel o candidate workers = true then return some ⟨candidate, h⟩
    let some ax := todo.find? (fun ax => !checkCBAxiom candidate ax) | return none
    let some added := obligations graph base ax | return none
    todo := todo.filter (· != ax)
    fs := added ++ fs
    keys := collectAll added keys
    let some labels := solve fs keys (keys.size + 1) initial | return none
    candidate := render graph edges base labels
  return none

/-- Fresh-node labels on `graph`, built as an extension so untouched storage stays shared. -/
private def renderExt (graph : CBCanonicalModel) (base : Nat) (labels : Labels) : CBCanonicalModel :=
  Id.run do
    let mut nc := graph.nodeClasses
    for x in [base:nc.size] do
      nc := nc.set! x {}
    for ((x, c), b) in labels.toList do
      if b then nc := nc.modify x (·.insert c)
    return extendCBModel graph nc #[] 0 (List.range' base (nc.size - base))

/-- An axiom the extension `g` of `m` violates, looked for only where `checkCBExtensionPrep`
    looks: the non-class axioms, and the class axioms the changed region can trigger.
    Untrusted: the checker decides. -/
private def violatedIn {o : Ontology} (prep : ExtPrep o) (m g : CBCanonicalModel) : Option Axiom :=
  match prep.fullAxioms.find? (fun ax => !checkCBAxiom g ax) with
  | some ax => some ax
  | none =>
    let axs := o.toArray
    let d := prep.depth
    let dist := regionDist m g d
    let region := (List.range g.numNodes).filter fun x => decide (dist.getD x 0 ≤ d)
    region.findSome? fun x => (relevantAt g prep.ix x).findSome? fun i =>
      match axs[i]? with
      | some ax => if (classAxiomExprs? ax).isSome && !nodeOK g ax x then some ax else none
      | none => none

/-- `complete` for an extension of a checked base `m`: candidates share `m`'s storage and are
    accepted by the incremental check (`checkCBExtensionPrep`), so each round costs time in
    proportion to the change instead of the whole graph. -/
def completeExt {o : Ontology} (prep : ExtPrep o) (m graph : CBCanonicalModel) (base : Nat) :
    Option { g : CBCanonicalModel // checkCBExtensionPrep prep m g = true } := Id.run do
  let mut initial : Labels := {}
  for x in [base:graph.numNodes] do
    for c in graph.nodeClasses.getD x {} do
      initial := initial.insert (x, c) true
  let mut seen : List Axiom := []
  let mut fs : List Formula := []
  let mut keys : Std.HashSet Atom := {}
  let mut candidate := graph
  for _ in [:o.length + 1] do
    if h : checkCBExtensionPrep prep m candidate = true then return some ⟨candidate, h⟩
    let some ax := violatedIn prep m candidate | return none
    if seen.contains ax then return none
    let some added := obligations graph base ax | return none
    seen := ax :: seen
    fs := added ++ fs
    keys := collectAll added keys
    let some labels := solve fs keys (keys.size + 1) initial | return none
    candidate := renderExt graph base labels
  return none

theorem checkedCounterexample {o : Ontology} {graph : CBCanonicalModel} {base workers : Nat}
    {result : {m : CBCanonicalModel // checkCBCanonicalModel o m workers = true}}
    (_ : complete o graph base workers = some result)
    {a b : IRI} {x : Nat} (hx : x < result.val.numNodes)
    (ha : result.val.hasCls a x = true) (hb : result.val.hasCls b x = false) :
    ¬ Entails Datatypes.realDatatypeMap o [.subClassOf (.named a) (.named b)] :=
  checkCBCanonicalModel_counter_sub result.property hx ha hb

#print axioms checkedCounterexample

end Sabrina.OWL2.FastCB.GraphSaturation
