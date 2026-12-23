import Std.Data.HashMap
import Std.Data.HashSet
import Sabrina.Semantics.OWL2.ClassHierarchy
import Sabrina.Calculi.Saturation.ParallelEL
import Sabrina.Frontend.Preprocess.Locality
import Sabrina.Calculi.Saturation.Horn.Saturate

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

/-! ### 1. `CBCanonicalModel` & Exact Interpretation Bridge -/

/-- Compact finite model indexed by node IDs `0 .. numNodes - 1`.
    `outAdj` is the authoritative object-property relation; `inAdj`, `clsNodes`,
    `roleOutNodes`, and `roleInNodes` are fast inverted indices verified by
    `checkAdjConsistent` so axiom checking runs in $O(|\mathcal{O}| \cdot \text{support})$
    instead of $O(|\mathcal{O}| \cdot |V|)$. -/
structure CBCanonicalModel where
  numNodes : Nat
  nodeClasses : Array (Std.HashSet IRI)
  outAdj : Array (Std.HashMap IRI (Array Nat))
  inAdj : Array (Std.HashMap IRI (Array Nat))
  clsNodes : Std.HashMap IRI (Array Nat) := {}
  roleOutNodes : Std.HashMap IRI (Array Nat) := {}
  roleInNodes : Std.HashMap IRI (Array Nat) := {}
  deriving Inhabited

/-- $O(\log n)$ binary search on a sorted `Array Nat`.
    Soundness (`binSearchContains_mem`) holds unconditionally for any array. -/
def binSearchContains (xs : Array Nat) (v : Nat) : Bool :=
  go xs v 0 xs.size xs.size
where
  go (xs : Array Nat) (v lo hi : Nat) : Nat → Bool
    | 0 => false
    | fuel + 1 =>
      if lo >= hi then false
      else
        let mid := lo + (hi - lo) / 2
        match xs[mid]? with
        | none => false
        | some u =>
          if u == v then true
          else if u < v then go xs v (mid + 1) hi fuel
          else go xs v lo mid fuel

def CBCanonicalModel.hasCls (m : CBCanonicalModel) (c : IRI) (x : Nat) : Bool :=
  if c == thing then true
  else if c == nothing then false
  else (m.nodeClasses.getD x {}).contains c

def CBCanonicalModel.outNeighbors (m : CBCanonicalModel) (r : IRI) (x : Nat) : Array Nat :=
  (m.outAdj.getD x {}).getD r #[]

def CBCanonicalModel.inNeighbors (m : CBCanonicalModel) (r : IRI) (x : Nat) : Array Nat :=
  (m.inAdj.getD x {}).getD r #[]

def CBCanonicalModel.hasNamedEdge (m : CBCanonicalModel) (r : IRI) (x y : Nat) : Bool :=
  if r == topObjectProperty then true
  else if r == bottomObjectProperty then false
  else (m.outNeighbors r x).contains y

def CBCanonicalModel.hasObjEdge (m : CBCanonicalModel) (r : ObjectProperty) (x y : Nat) : Bool :=
  match r with
  | .named p => m.hasNamedEdge p x y
  | .inverse p => m.hasNamedEdge p y x

/-- Strictly ascending check on `Array Nat` — implies both `Nodup` and `< bound`. -/
def isStrictSortedLt (xs : Array Nat) (bound : Nat) : Bool :=
  allRangeSeq (fun j =>
    match xs[j]? with
    | none => false
    | some v =>
      v < bound &&
      if j == 0 then true
      else match xs[j - 1]? with
        | some prev => prev < v
        | none => false) 0 xs.size

/-- Build an OWL 2 `Interpretation dm` (for arbitrary `dm : DatatypeMap`) from `m`. -/
def CBCanonicalModel.toInterpretation (dm : DatatypeMap) (m : CBCanonicalModel)
    (hne : 0 < m.numNodes) : Interpretation dm where
  Object := Fin m.numNodes
  objectNonempty := ⟨⟨0, hne⟩⟩
  Data := Option dm.Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := fun h => Option.some.inj h
  classes c x := m.hasCls c x.val = true
  objectProperties r x y := m.hasNamedEdge r x.val y.val = true
  dataProperties p _ _ := p = topDataProperty
  individuals _ := ⟨0, hne⟩
  datatypes r y :=
    if r = literalDatatype then True
    else match y with
      | some v => dm.valueSpace r v
      | none => False
  literalValue l := dm.lexicalValue l
  lexicalAgreement _ _ h := h
  named _ := True
  namedIndividual _ := trivial
  thingExt := fun x => by simp [CBCanonicalModel.hasCls]
  nothingExt := fun x => by simp [CBCanonicalModel.hasCls, thing, nothing]
  topObjectExt := fun x y => by simp [CBCanonicalModel.hasNamedEdge]
  bottomObjectExt := fun x y => by
    simp [CBCanonicalModel.hasNamedEdge, topObjectProperty, bottomObjectProperty]
  topDataExt := fun _ _ => rfl
  bottomDataExt := fun _ _ h => by simp [topDataProperty, bottomDataProperty] at h
  literalDatatypeExt := fun _ => by simp
  datatypeAgreement := fun r hr y => by
    have hne' : r ≠ literalDatatype := fun he => dm.literal_not_builtin (he ▸ hr)
    simp only [hne', ↓reduceIte]
    cases y with
    | none => simp
    | some v =>
      constructor
      · intro hv; exact ⟨v, hv, rfl⟩
      · rintro ⟨w, hw, heq⟩; cases heq; exact hw

/-! ### 2. Adjacency Consistency & Fast Exact `ClassExpr` Evaluator -/

/-- Verify that `outAdj` and `inAdj` are strictly sorted, bounded by `numNodes`,
    exact converses of each other, and complete with respect to the inverted
    indices `clsNodes`, `roleOutNodes`, and `roleInNodes`. -/
def checkAdjConsistent (m : CBCanonicalModel) (numWorkers : Nat := 8) : Bool :=
  m.numNodes > 0 &&
  m.outAdj.size == m.numNodes &&
  m.inAdj.size == m.numNodes &&
  allRangePar m.numNodes (fun x =>
    let clsOk := (m.nodeClasses.getD x {}).toList.all fun c =>
      binSearchContains (m.clsNodes.getD c #[]) x
    let outOk := (m.outAdj.getD x {}).toList.all fun (r, ys) =>
      isStrictSortedLt ys m.numNodes &&
      (ys.isEmpty || binSearchContains (m.roleOutNodes.getD r #[]) x) &&
      ys.all fun y => binSearchContains (m.inNeighbors r y) x
    let inOk := (m.inAdj.getD x {}).toList.all fun (r, ys) =>
      isStrictSortedLt ys m.numNodes &&
      (ys.isEmpty || binSearchContains (m.roleInNodes.getD r #[]) x) &&
      ys.all fun y => binSearchContains (m.outNeighbors r y) x
    clsOk && outOk && inOk) numWorkers

/-- Neighbors of `x` along oriented property `r` (returns `none` for `topObjectProperty`,
    which ranges over all `0 .. m.numNodes - 1`). -/
def CBCanonicalModel.neighbors? (m : CBCanonicalModel) (r : ObjectProperty) (x : Nat) :
    Option (Array Nat) :=
  match r with
  | .named p =>
    if p == topObjectProperty then none
    else if p == bottomObjectProperty then some #[]
    else some (m.outNeighbors p x)
  | .inverse p =>
    if p == topObjectProperty then none
    else if p == bottomObjectProperty then some #[]
    else some (m.inNeighbors p x)

/-- Count elements of `xs` for which `p y = some true`, returning `none` if any returns `none`. -/
def countOptArray (xs : Array Nat) (p : Nat → Option Bool) : Option Nat :=
  xs.foldl (fun acc y =>
    match acc, p y with
    | some cnt, some true => some (cnt + 1)
    | some cnt, some false => some cnt
    | _, _ => none) (some 0)

/-- Count `y ∈ [0, n)` for which `p y = some true`. -/
def countOptRange (n : Nat) (p : Nat → Option Bool) : Option Nat :=
  let rec go (i fuel acc : Nat) : Option Nat :=
    match fuel with
    | 0 => some acc
    | k + 1 =>
      match p i with
      | some true => go (i + 1) k (acc + 1)
      | some false => go (i + 1) k acc
      | none => none
  go 0 n 0

/-- Exact 2-valued evaluator for Horn-$\mathcal{SHIQ}$ `ClassExpr`s on `CBCanonicalModel`.
    Returns `none` on unsupported constructors (nominals, data expressions). -/
def evalClassExpr (m : CBCanonicalModel) (x : Nat) : ClassExpr → Option Bool
  | .named c => some (m.hasCls c x)
  | .complement c => (evalClassExpr m x c).map (! ·)
  | .intersection a b =>
    match evalClassExpr m x a with
    | some false => some false
    | some true => evalClassExpr m x b
    | none => none
  | .union a b =>
    match evalClassExpr m x a with
    | some true => some true
    | some false => evalClassExpr m x b
    | none => none
  | .objectSome r f =>
    match m.neighbors? r x with
    | some ys =>
      ys.foldl (fun acc y =>
        match acc with
        | some true => some true
        | some false => evalClassExpr m y f
        | none => none) (some false)
    | none =>
      (countOptRange m.numNodes (fun y => evalClassExpr m y f)).map (· ≥ 1)
  | .objectAll r f =>
    match m.neighbors? r x with
    | some ys =>
      ys.foldl (fun acc y =>
        match acc with
        | some false => some false
        | some true => evalClassExpr m y f
        | none => none) (some true)
    | none =>
      (countOptRange m.numNodes (fun y => evalClassExpr m y f)).map (· == m.numNodes)
  | .objectSelf r => some (m.hasObjEdge r x x)
  | .objectMin n r f =>
    match m.neighbors? r x with
    | some ys => (countOptArray ys (fun y => evalClassExpr m y f)).map (· ≥ n)
    | none => (countOptRange m.numNodes (fun y => evalClassExpr m y f)).map (· ≥ n)
  | .objectMax n r f =>
    match m.neighbors? r x with
    | some ys => (countOptArray ys (fun y => evalClassExpr m y f)).map (· ≤ n)
    | none => (countOptRange m.numNodes (fun y => evalClassExpr m y f)).map (· ≤ n)
  | .objectExact n r f =>
    match m.neighbors? r x with
    | some ys => (countOptArray ys (fun y => evalClassExpr m y f)).map (· == n)
    | none => (countOptRange m.numNodes (fun y => evalClassExpr m y f)).map (· == n)
  | _ => none

def listToFins (num : Nat) : (ls : List Nat) → (∀ y ∈ ls, y < num) → List (Fin num)
  | [], _ => []
  | y :: tl, h =>
    ⟨y, h y (List.mem_cons_self ..)⟩ ::
      listToFins num tl (fun z hz => h z (List.mem_cons_of_mem _ hz))

end Sabrina.OWL2.HornCB
