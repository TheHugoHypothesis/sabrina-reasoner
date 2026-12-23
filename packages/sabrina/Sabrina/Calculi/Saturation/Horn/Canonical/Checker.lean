import Sabrina.Calculi.Saturation.Horn.Canonical.Model

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

/-! ### 4. Parallel Axiom Checker & Soundness Theorem -/

/-- Check `∀ y, r(x, y) → P y` using `neighbors?` in $O(\text{deg}(x))$. -/
def allNeighborsCheck (m : CBCanonicalModel) (r : ObjectProperty) (x : Nat) (p : Nat → Bool) : Bool :=
  match m.neighbors? r x with
  | some ys => ys.all p
  | none => allRangeSeq p 0 m.numNodes

/-- Check `rolePath m rs x z → m.hasObjEdge s x z` for all `z` reachable from `x` along `rs`. -/
def checkRoleChainFrom (m : CBCanonicalModel) (s : ObjectProperty) (x : Nat) :
    List ObjectProperty → Nat → Bool
  | [], cur => m.hasObjEdge s x cur
  | r :: rs, cur => allNeighborsCheck m r cur (fun nxt => checkRoleChainFrom m s x rs nxt)

def checkDisjointGo (m : CBCanonicalModel) (x : Nat) (seenTrue : Bool) : List ClassExpr → Bool
  | [] => true
  | c :: rest =>
    match evalClassExpr m x c with
    | none => false
    | some false => checkDisjointGo m x seenTrue rest
    | some true => if seenTrue then false else checkDisjointGo m x true rest

def checkDisjointUnionGo (m : CBCanonicalModel) (x : Nat) (cnt : Nat) : List ClassExpr → Option Nat
  | [] => some cnt
  | c :: rest =>
    match evalClassExpr m x c with
    | none => none
    | some false => checkDisjointUnionGo m x cnt rest
    | some true => checkDisjointUnionGo m x (cnt + 1) rest

/-- Check `p` on every node in `cands?` (or all `0 .. m.numNodes - 1` when `none`). -/
def checkNodes (m : CBCanonicalModel) (cands? : Option (Array Nat)) (p : Nat → Bool) : Bool :=
  match cands? with
  | some xs => xs.all p
  | none => allRangeSeq p 0 m.numNodes

/-- Candidate source nodes that can have an outgoing `r`-edge in `m` (`none` = all nodes). -/
def roleSourceNodes? (m : CBCanonicalModel) : ObjectProperty → Option (Array Nat)
  | .named p =>
    if p == topObjectProperty then none
    else if p == bottomObjectProperty then some #[]
    else some (m.roleOutNodes.getD p #[])
  | .inverse p =>
    if p == topObjectProperty then none
    else if p == bottomObjectProperty then some #[]
    else some (m.roleInNodes.getD p #[])

/-- Predecessor nodes of `ys` along `r` (nodes `x` with `r(x, y)` for some `y ∈ ys`),
    aborting and returning `none` if the total size would exceed `limit`. -/
def rolePredecessors? (m : CBCanonicalModel) (r : ObjectProperty) (ys : Array Nat) (limit : Nat) :
    Option (Array Nat) :=
  match r with
  | .named p =>
    if p == topObjectProperty then none
    else if p == bottomObjectProperty then some #[]
    else
      ys.foldl (fun acc? y =>
        match acc? with
        | none => none
        | some acc =>
          let xs := m.inNeighbors p y
          if acc.size + xs.size > limit then none
          else some (acc ++ xs)) (some #[])
  | .inverse p =>
    if p == topObjectProperty then none
    else if p == bottomObjectProperty then some #[]
    else
      ys.foldl (fun acc? y =>
        match acc? with
        | none => none
        | some acc =>
          let xs := m.outNeighbors p y
          if acc.size + xs.size > limit then none
          else some (acc ++ xs)) (some #[])

/-- Candidate nodes where `ClassExpr` can hold in `m` (`none` = all nodes).
    Intersects/unions support sets and projects existential fillers backward along
    `inAdj`/`outAdj` so nested expressions like `∃has_part.(PATO_1 ⊓ ∃inheres_in.UBERON_2)`
    evaluate in $O(\text{filler-support})$ instead of scanning every `has_part` source. -/
def candidateNodes? (m : CBCanonicalModel) : ClassExpr → Option (Array Nat)
  | .named c =>
    if c == thing then none
    else if c == nothing then some #[]
    else some (m.clsNodes.getD c #[])
  | .intersection a b =>
    match candidateNodes? m a, candidateNodes? m b with
    | some xa, some xb => if xa.size ≤ xb.size then some xa else some xb
    | some xa, none => some xa
    | none, some xb => some xb
    | none, none => none
  | .union a b =>
    match candidateNodes? m a, candidateNodes? m b with
    | some xa, some xb => some (xa ++ xb)
    | _, _ => none
  | .objectSome r f | .objectMin (_ + 1) r f | .objectExact (_ + 1) r f =>
    match roleSourceNodes? m r with
    | none => none
    | some srcs =>
      match candidateNodes? m f with
      | some ys =>
        if ys.size ≤ srcs.size then
          match rolePredecessors? m r ys srcs.size with
          | some preds => some preds
          | none => some srcs
        else some srcs
      | none => some srcs
  | .objectSelf r => roleSourceNodes? m r
  | _ => none

/-- Helper for pairwise `DisjointObjectProperties` checking in `checkCBAxiom`. -/
def checkDisjointObjProps (m : CBCanonicalModel) : List ObjectProperty → Bool
  | [] => true
  | r :: rest =>
    rest.all (fun s =>
      checkNodes m (roleSourceNodes? m r) fun x =>
        allNeighborsCheck m r x (fun y => !m.hasObjEdge s x y)) &&
    checkDisjointObjProps m rest

/-- Check a single `Axiom` on `m` in $O(\text{support})$ using inverted indices
    (assuming `checkAdjConsistent m`). -/
def checkCBAxiom (m : CBCanonicalModel) : Axiom → Bool
  | .subClassOf a b =>
    checkNodes m (candidateNodes? m a) fun x =>
      match evalClassExpr m x a with
      | some false => true
      | some true => evalClassExpr m x b == some true
      | none => false
  | .equivalentClasses cs =>
    match cs with
    | [] | [_] => true
    | [c0, c1] =>
      match candidateNodes? m c0, candidateNodes? m c1 with
      | some xs0, some xs1 =>
        let chk (x : Nat) : Bool :=
          match evalClassExpr m x c0, evalClassExpr m x c1 with
          | some v0, some v1 => v0 == v1
          | _, _ => false
        xs0.all chk && xs1.all chk
      | _, _ =>
        allRangeSeq (fun x =>
          match evalClassExpr m x c0 with
          | none => false
          | some v0 => evalClassExpr m x c1 == some v0) 0 m.numNodes
    | c0 :: rest =>
      allRangeSeq (fun x =>
        match evalClassExpr m x c0 with
        | none => false
        | some v0 => rest.all fun c => evalClassExpr m x c == some v0) 0 m.numNodes
  | .disjointClasses cs =>
    match cs with
    | [a, b] =>
      let cands? := match candidateNodes? m a, candidateNodes? m b with
        | some xa, some xb => if xa.size ≤ xb.size then some xa else some xb
        | some xa, none => some xa
        | none, some xb => some xb
        | none, none => none
      checkNodes m cands? (fun x => checkDisjointGo m x false [a, b])
    | _ =>
      allRangeSeq (fun x => checkDisjointGo m x false cs) 0 m.numNodes
  | .disjointUnion h cs =>
    allRangeSeq (fun x =>
      let hx := m.hasCls h x
      match checkDisjointUnionGo m x 0 cs with
      | none => false
      | some cnt => if hx then cnt == 1 else cnt == 0) 0 m.numNodes
  | .subObjectProperty r s =>
    checkNodes m (roleSourceNodes? m r) fun x =>
      allNeighborsCheck m r x (fun y => m.hasObjEdge s x y)
  | .subObjectPropertyChain rs s =>
    let cands? := match rs with
      | r0 :: _ => roleSourceNodes? m r0
      | [] => none
    checkNodes m cands? (fun x => checkRoleChainFrom m s x rs x)
  | .equivalentObjectProperties rs =>
    match rs with
    | [] | [_] => true
    | r0 :: rest =>
      rest.all fun r =>
        checkNodes m (roleSourceNodes? m r0) (fun x => allNeighborsCheck m r0 x (fun y => m.hasObjEdge r x y)) &&
        checkNodes m (roleSourceNodes? m r) (fun x => allNeighborsCheck m r x (fun y => m.hasObjEdge r0 x y))
  | .inverseObjectProperties r s =>
    checkNodes m (roleSourceNodes? m r) (fun x => allNeighborsCheck m r x (fun y => m.hasObjEdge s y x)) &&
    checkNodes m (roleSourceNodes? m s) (fun x => allNeighborsCheck m s x (fun y => m.hasObjEdge r y x))
  | .symmetricObjectProperty r =>
    checkNodes m (roleSourceNodes? m r) fun x =>
      allNeighborsCheck m r x (fun y => m.hasObjEdge r y x)
  | .transitiveObjectProperty r =>
    checkNodes m (roleSourceNodes? m r) fun x =>
      allNeighborsCheck m r x (fun y =>
        allNeighborsCheck m r y (fun z => m.hasObjEdge r x z))
  | .reflexiveObjectProperty r =>
    allRangeSeq (fun x => m.hasObjEdge r x x) 0 m.numNodes
  | .irreflexiveObjectProperty r =>
    checkNodes m (roleSourceNodes? m r) fun x => !m.hasObjEdge r x x
  | .asymmetricObjectProperty r =>
    checkNodes m (roleSourceNodes? m r) fun x =>
      allNeighborsCheck m r x (fun y => !m.hasObjEdge r y x)
  | .disjointObjectProperties rs => checkDisjointObjProps m rs
  | .objectPropertyDomain r dom =>
    checkNodes m (roleSourceNodes? m r) fun x =>
      match m.neighbors? r x with
      | some ys => if ys.isEmpty then true else evalClassExpr m x dom == some true
      | none => evalClassExpr m x dom == some true
  | .objectPropertyRange r rng =>
    checkNodes m (roleSourceNodes? m r) fun x =>
      allNeighborsCheck m r x (fun y => evalClassExpr m y rng == some true)
  | .functionalObjectProperty r =>
    checkNodes m (roleSourceNodes? m r) fun x =>
      match m.neighbors? r x with
      | some ys => ys.size ≤ 1
      | none => m.numNodes ≤ 1
  | .inverseFunctionalObjectProperty r =>
    checkNodes m (roleSourceNodes? m r.converse) fun x =>
      match m.neighbors? r.converse x with
      | some ys => ys.size ≤ 1
      | none => m.numNodes ≤ 1
  | _ => false

/-- Parallel kernel-verified model checker for `o` on `CBCanonicalModel`. -/
def checkCBCanonicalModel (o : Ontology) (m : CBCanonicalModel) (numWorkers : Nat := 8) : Bool :=
  let axArr := o.toArray
  checkAdjConsistent m numWorkers &&
  allRangePar axArr.size (fun idx =>
    match axArr[idx]? with
    | some ax => checkCBAxiom m ax
    | none => false) numWorkers

end Sabrina.OWL2.HornCB
