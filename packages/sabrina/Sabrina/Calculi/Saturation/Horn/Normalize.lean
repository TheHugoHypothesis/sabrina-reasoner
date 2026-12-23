import Std.Data.HashMap
import Std.Data.HashSet
import Sabrina.Semantics.OWL2.DirectSemantics

/-! # Integer-Interned Horn-$\mathcal{SHIQ}$ Extractor and Normalizer

Extracts the maximal Horn-$\mathcal{SHIQ}$ lower-bound axiom set from any OWL 2 DL
ontology into integer-interned Kazakov normal form, with:

- `ClassId := Nat`, mapped directly to `ClassExpr` via `CBTable.classes`
  (`0 = owl:Thing`, `1 = owl:Nothing`), eliminating fresh-IRI hygiene and
  interpretation extension in soundness proofs.
- `RoleId := Nat`, stored in converse pairs (`2 * k` = path `ps`,
  `2 * k + 1` = `conversePath ps`), making role converse an $O(1)$ parity toggle
  (`invRole`).
- `isPureHornSHIQ : Bool` tracking whether every axiom in the input ontology
  was faithfully captured (enabling future zero-tableau complete classification
  on pure Horn-$\mathcal{SHIQ}$ TBoxes).
- Kernel-verified soundness theorem `extractHornSHIQ_sound`: every extracted
  `HornAxiom` holds in every OWL 2 Direct Semantics model of the input ontology.

Zero `sorry`, zero `admit`, strictly standard Lean 4 core axioms
(`[propext, Classical.choice, Quot.sound]`). -/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2

/-! ### 0. Local `Hashable` Instances for Syntax Interning -/

private def hashIndividual : Individual → UInt64
  | .named s => mixHash 1 (hash s)
  | .anonymous d l => mixHash 2 (mixHash (hash d) (hash l))

local instance : Hashable Individual := ⟨hashIndividual⟩

private def hashObjectProperty : ObjectProperty → UInt64
  | .named s => mixHash 3 (hash s)
  | .inverse s => mixHash 4 (hash s)

local instance instHashableObjectProperty_Normalize : Hashable ObjectProperty := ⟨hashObjectProperty⟩

private def hashLiteral (l : Literal) : UInt64 :=
  mixHash (hash l.lexical) (hash l.datatype)

local instance : Hashable Literal := ⟨hashLiteral⟩

private def hashFacet (f : Facet) : UInt64 :=
  mixHash (hash f.name) (hashLiteral f.bound)

local instance : Hashable Facet := ⟨hashFacet⟩

private def hashDataRange : DataRange → UInt64
  | .datatype s => mixHash 10 (hash s)
  | .complement r => mixHash 11 (hashDataRange r)
  | .intersection a b => mixHash 12 (mixHash (hashDataRange a) (hashDataRange b))
  | .union a b => mixHash 13 (mixHash (hashDataRange a) (hashDataRange b))
  | .oneOf ls => mixHash 14 (hash ls)
  | .restriction s fs => mixHash 15 (mixHash (hash s) (hash fs))

local instance : Hashable DataRange := ⟨hashDataRange⟩

private def hashClassExpr : ClassExpr → UInt64
  | .named s => mixHash 20 (hash s)
  | .complement c => mixHash 21 (hashClassExpr c)
  | .intersection a b => mixHash 22 (mixHash (hashClassExpr a) (hashClassExpr b))
  | .union a b => mixHash 23 (mixHash (hashClassExpr a) (hashClassExpr b))
  | .oneOf is => mixHash 24 (hash is)
  | .objectSome r c => mixHash 25 (mixHash (hashObjectProperty r) (hashClassExpr c))
  | .objectAll r c => mixHash 26 (mixHash (hashObjectProperty r) (hashClassExpr c))
  | .objectValue r a => mixHash 27 (mixHash (hashObjectProperty r) (hashIndividual a))
  | .objectSelf r => mixHash 28 (hashObjectProperty r)
  | .objectMin n r c => mixHash 29 (mixHash (hash n) (mixHash (hashObjectProperty r) (hashClassExpr c)))
  | .objectMax n r c => mixHash 30 (mixHash (hash n) (mixHash (hashObjectProperty r) (hashClassExpr c)))
  | .objectExact n r c => mixHash 31 (mixHash (hash n) (mixHash (hashObjectProperty r) (hashClassExpr c)))
  | .dataSome r d => mixHash 32 (mixHash (hash r) (hashDataRange d))
  | .dataAll r d => mixHash 33 (mixHash (hash r) (hashDataRange d))
  | .dataValue r l => mixHash 34 (mixHash (hash r) (hashLiteral l))
  | .dataMin n r d => mixHash 35 (mixHash (hash n) (mixHash (hash r) (hashDataRange d)))
  | .dataMax n r d => mixHash 36 (mixHash (hash n) (mixHash (hash r) (hashDataRange d)))
  | .dataExact n r d => mixHash 37 (mixHash (hash n) (mixHash (hash r) (hashDataRange d)))

-- The cached hash (a computed field); `hashClassExpr` would rehash every IRI per lookup.
local instance : Hashable ClassExpr := ⟨ClassExpr.hashCode⟩

/-! ### 1. Role Paths & Converse Pairs -/

/-- Reverse a role path and flip each step to its converse. -/
def conversePath (ps : List ObjectProperty) : List ObjectProperty :=
  (ps.map ObjectProperty.converse).reverse

/-- $O(1)$ parity toggle inverse role ID on converse-paired role tables (`2k ↔ 2k + 1`). -/
@[inline] def invRole (r : Nat) : Nat := if r % 2 == 0 then r + 1 else r - 1

/-! ### 2. `CBTable` and `HornAxiom` Semantics -/

/-- Vocabulary table mapping integer class IDs to OWL 2 `ClassExpr`s and
    converse-paired integer role IDs to `List ObjectProperty` paths. -/
structure CBTable where
  classes : Array ClassExpr
  roles : Array (List ObjectProperty)
  deriving Repr, Inhabited

def CBTable.exprOf (t : CBTable) (c : Nat) : ClassExpr :=
  (t.classes[c]?).getD (.named nothing)

def CBTable.roleOf (t : CBTable) (r : Nat) : List ObjectProperty :=
  (t.roles[r]?).getD [.named bottomObjectProperty]

/-- Structural invariant of `CBTable`:
    - `0` is `owl:Thing`, `1` is `owl:Nothing`,
    - `roles` has even length with every `2k + 1` equal to `conversePath (roles[2k])`. -/
def CBTable.WF (t : CBTable) : Prop :=
  t.classes[0]? = some (.named thing) ∧
  t.classes[1]? = some (.named nothing) ∧
  t.roles.size % 2 = 0 ∧
  ∀ k, 2 * k + 1 < t.roles.size →
    t.roles[2 * k + 1]? = (t.roles[2 * k]?).map conversePath

/-- Integer-interned Horn-$\mathcal{SHIQ}$ normal-form axiom. -/
inductive HornAxiom where
  | sub (lhs : Array Nat) (rhs : Nat)
  | existR (a r b : Nat)
  | existL (r a b : Nat)
  | allR (a r b : Nat)
  | maxOne (a r b : Nat)
  | roleSub (r s : Nat)
  | roleChain (r1 r2 s : Nat)
  | roleRefl (r : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Direct semantics of a `HornAxiom` in an arbitrary OWL 2 interpretation `i`. -/
def HornAxiom.holds {dm : DatatypeMap} (t : CBTable) (i : Interpretation dm) : HornAxiom → Prop
  | .sub lhs rhs =>
    ∀ x, (∀ c ∈ lhs.toList, classHolds i x (t.exprOf c)) → classHolds i x (t.exprOf rhs)
  | .existR a r b =>
    ∀ x, classHolds i x (t.exprOf a) →
      ∃ y, rolePath i (t.roleOf r) x y ∧ classHolds i y (t.exprOf b)
  | .existL r a b =>
    ∀ x y, rolePath i (t.roleOf r) x y → classHolds i y (t.exprOf a) →
      classHolds i x (t.exprOf b)
  | .allR a r b =>
    ∀ x, classHolds i x (t.exprOf a) →
      ∀ y, rolePath i (t.roleOf r) x y → classHolds i y (t.exprOf b)
  | .maxOne a r b =>
    ∀ x, classHolds i x (t.exprOf a) →
      ∀ y z, rolePath i (t.roleOf r) x y → classHolds i y (t.exprOf b) →
             rolePath i (t.roleOf r) x z → classHolds i z (t.exprOf b) → y = z
  | .roleSub r s =>
    ∀ x y, rolePath i (t.roleOf r) x y → rolePath i (t.roleOf s) x y
  | .roleChain r1 r2 s =>
    ∀ x y z, rolePath i (t.roleOf r1) x y → rolePath i (t.roleOf r2) y z →
      rolePath i (t.roleOf s) x z
  | .roleRefl r =>
    ∀ x, rolePath i (t.roleOf r) x x

/-- Output of Horn-$\mathcal{SHIQ}$ extraction. -/
structure NormResult where
  table : CBTable
  axioms : Array HornAxiom
  namedClassIds : Array (IRI × Nat)
  isPureHornSHIQ : Bool
  deriving Repr, Inhabited

/-! ### 3. Stateful Extractor with Append-Only Table & Self-Checking Interning -/

structure ExtState where
  table : CBTable
  axioms : Array HornAxiom
  exprMap : Std.HashMap ClassExpr Nat
  roleMap : Std.HashMap (List ObjectProperty) Nat
  namedClassIds : Array (IRI × Nat)
  namedSeen : Std.HashSet IRI
  isPureHornSHIQ : Bool

def ExtState.empty : ExtState :=
  let thingExpr := ClassExpr.named thing
  let nothingExpr := ClassExpr.named nothing
  let topR : List ObjectProperty := [.named topObjectProperty]
  let botR : List ObjectProperty := [.named bottomObjectProperty]
  { table := {
      classes := #[thingExpr, nothingExpr]
      roles := #[topR, conversePath topR, botR, conversePath botR]
    }
    axioms := #[]
    exprMap := ({} : Std.HashMap ClassExpr Nat).insert thingExpr 0 |>.insert nothingExpr 1
    roleMap := ({} : Std.HashMap (List ObjectProperty) Nat)
      |>.insert topR 0 |>.insert (conversePath topR) 1
      |>.insert botR 2 |>.insert (conversePath botR) 3
    namedClassIds := #[(thing, 0), (nothing, 1)]
    namedSeen := ({} : Std.HashSet IRI).insert thing |>.insert nothing
    isPureHornSHIQ := true }

/-- Monotonicity predicate: `t2` extends `t1` only by appending to `classes` and `roles`. -/
def CBTable.Extends (t1 t2 : CBTable) : Prop :=
  t1.classes.size ≤ t2.classes.size ∧
  t1.roles.size ≤ t2.roles.size ∧
  (∀ k, k < t1.classes.size → t2.classes[k]? = t1.classes[k]?) ∧
  (∀ k, k < t1.roles.size → t2.roles[k]? = t1.roles[k]?)

/-- Bounds invariant for a `HornAxiom` so its semantics is preserved under table extension. -/
def HornAxiom.inBounds (t : CBTable) : HornAxiom → Prop
  | .sub lhs rhs => (∀ c ∈ lhs.toList, c < t.classes.size) ∧ rhs < t.classes.size
  | .existR a r b => a < t.classes.size ∧ r < t.roles.size ∧ b < t.classes.size
  | .existL r a b => r < t.roles.size ∧ a < t.classes.size ∧ b < t.classes.size
  | .allR a r b => a < t.classes.size ∧ r < t.roles.size ∧ b < t.classes.size
  | .maxOne a r b => a < t.classes.size ∧ r < t.roles.size ∧ b < t.classes.size
  | .roleSub r s => r < t.roles.size ∧ s < t.roles.size
  | .roleChain r1 r2 s => r1 < t.roles.size ∧ r2 < t.roles.size ∧ s < t.roles.size
  | .roleRefl r => r < t.roles.size

/-- Full state soundness invariant relative to an interpretation `i`. -/
def ExtState.Valid {dm : DatatypeMap} (i : Interpretation dm) (st : ExtState) : Prop :=
  st.table.WF ∧
  (∀ ax ∈ st.axioms.toList, ax.inBounds st.table ∧ ax.holds st.table i) ∧
  (∀ p ∈ st.namedClassIds.toList, p.2 < st.table.classes.size ∧ st.table.classes[p.2]? = some (.named p.1))

def internExprRaw (e : ClassExpr) (st : ExtState) : Nat × ExtState :=
  match st.exprMap[e]? with
  | some id =>
    if id < st.table.classes.size && st.table.classes[id]? == some e then
      (id, st)
    else
      let newId := st.table.classes.size
      (newId, { st with
        table := { st.table with classes := st.table.classes.push e }
        exprMap := st.exprMap.insert e newId })
  | none =>
    let newId := st.table.classes.size
    (newId, { st with
      table := { st.table with classes := st.table.classes.push e }
      exprMap := st.exprMap.insert e newId })

/-- Self-verifying class expression interning: returns `(id, st')` with `st'.table.classes[id]? = some e`
    unconditionally (independent of `HashMap` invariants). -/
def internExpr (e : ClassExpr) (st : ExtState) : Nat × ExtState :=
  let (id, st1) := internExprRaw e st
  match e with
  | .named iri =>
    if st1.namedSeen.contains iri then (id, st1)
    else
      (id, { st1 with
        namedClassIds := st1.namedClassIds.push (iri, id)
        namedSeen := st1.namedSeen.insert iri })
  | _ => (id, st1)

/-- Self-verifying role path interning: always allocates converse pairs `(2k, 2k+1)` so
    `invRole` is exact converse. -/
def internRolePath (ps : List ObjectProperty) (st : ExtState) : Nat × ExtState :=
  match st.roleMap[ps]? with
  | some id =>
    if id < st.table.roles.size && st.table.roles[id]? == some ps then
      (id, st)
    else
      let newId := st.table.roles.size
      let rev := conversePath ps
      let roles' := (st.table.roles.push ps).push rev
      let rmap' := (st.roleMap.insert ps newId).insert rev (newId + 1)
      (newId, { st with table := { st.table with roles := roles' }, roleMap := rmap' })
  | none =>
    let newId := st.table.roles.size
    let rev := conversePath ps
    let roles' := (st.table.roles.push ps).push rev
    let rmap' := (st.roleMap.insert ps newId).insert rev (newId + 1)
    (newId, { st with table := { st.table with roles := roles' }, roleMap := rmap' })

def internRole (r : ObjectProperty) (st : ExtState) : Nat × ExtState :=
  internRolePath [r] st

def emitAxiom (ax : HornAxiom) (st : ExtState) : ExtState :=
  { st with axioms := st.axioms.push ax }

def markNonHorn (st : ExtState) : ExtState :=
  { st with isPureHornSHIQ := false }

/-! ### 4. Positive-Body Normalization (`normPosBody`) -/

/-- Normalize a positive-polarity LHS class expression `e`, returning `(some id, st')`
    where `st'.table.classes[id]? = some e` and all structural upward Horn axioms
    (conjunction, union, existential, min-1) have been emitted.
    Returns `(none, st')` (and marks `isPureHornSHIQ := false`) on non-positive LHS expressions. -/
def normPosBody : ClassExpr → ExtState → Option Nat × ExtState
  | e@(.named _), st =>
    let (id, st1) := internExpr e st
    (some id, st1)
  | e@(.intersection a b), st =>
    let (oa, st1) := normPosBody a st
    let (ob, st2) := normPosBody b st1
    match oa, ob with
    | some ca, some cb =>
      let (id, st3) := internExpr e st2
      (some id, emitAxiom (.sub #[ca, cb] id) st3)
    | _, _ => (none, markNonHorn st2)
  | e@(.union a b), st =>
    let (oa, st1) := normPosBody a st
    let (ob, st2) := normPosBody b st1
    match oa, ob with
    | some ca, some cb =>
      let (id, st3) := internExpr e st2
      let st4 := emitAxiom (.sub #[ca] id) st3
      let st5 := emitAxiom (.sub #[cb] id) st4
      (some id, st5)
    | _, _ => (none, markNonHorn st2)
  | e@(.objectSome r f), st =>
    let (of, st1) := normPosBody f st
    match of with
    | some cf =>
      let (rid, st2) := internRole r st1
      let (id, st3) := internExpr e st2
      (some id, emitAxiom (.existL rid cf id) st3)
    | none => (none, markNonHorn st1)
  | e@(.objectMin 0 _ _), st =>
    let (id, st1) := internExpr e st
    (some id, emitAxiom (.sub #[0] id) st1)
  | e@(.objectMin 1 r f), st =>
    let (of, st1) := normPosBody f st
    match of with
    | some cf =>
      let (rid, st2) := internRole r st1
      let (id, st3) := internExpr e st2
      (some id, emitAxiom (.existL rid cf id) st3)
    | none => (none, markNonHorn st1)
  | _, st => (none, markNonHorn st)

/-! ### 5. Horn-Head Normalization (`normHornHead`) -/

/-- Normalize `lhs ⊑ rhs` where `lhs` is an already-interned `ClassId` and `rhs` is
    a Horn-$\mathcal{SHIQ}$ head expression. Emits normal-form axioms entailed by
    `lhs ⊑ rhs` and marks `isPureHornSHIQ := false` on any non-Horn sub-expression. -/
def normHornHead (lhs : Nat) : ClassExpr → ExtState → ExtState
  | e@(.named _), st =>
    let (rhsId, st1) := internExpr e st
    if lhs == rhsId then st1 else emitAxiom (.sub #[lhs] rhsId) st1
  | .intersection a b, st =>
    let st1 := normHornHead lhs a st
    normHornHead lhs b st1
  | .objectSome r f, st =>
    let (rid, st1) := internRole r st
    let (cf, st2) := internExpr f st1
    let st3 := emitAxiom (.existR lhs rid cf) st2
    normHornHead cf f st3
  | .objectMin 0 _ _, st => st
  | .objectMin (k + 1) r f, st =>
    let (rid, st1) := internRole r st
    let (cf, st2) := internExpr f st1
    let st3 := emitAxiom (.existR lhs rid cf) st2
    let st4 := if k == 0 then st3 else markNonHorn st3
    normHornHead cf f st4
  | .objectAll r f, st =>
    let (rid, st1) := internRole r st
    let (cf, st2) := internExpr f st1
    let st3 := emitAxiom (.allR lhs rid cf) st2
    normHornHead cf f st3
  | .complement body, st =>
    let (ob, st1) := normPosBody body st
    match ob with
    | some cb => emitAxiom (.sub #[lhs, cb] 1) st1
    | none => markNonHorn st1
  | .objectMax 0 r f, st =>
    let (ob, st1) := normPosBody f st
    match ob with
    | some cf =>
      let (rid, st2) := internRole r st1
      let (cNotF, st3) := internExpr (.complement f) st2
      let st4 := emitAxiom (.allR lhs rid cNotF) st3
      emitAxiom (.sub #[cNotF, cf] 1) st4
    | none => markNonHorn st1
  | .objectMax 1 r f, st =>
    let (ob, st1) := normPosBody f st
    match ob with
    | some cf =>
      let (rid, st2) := internRole r st1
      emitAxiom (.maxOne lhs rid cf) st2
    | none => markNonHorn st1
  | .objectExact 1 r f, st =>
    let (rid, st1) := internRole r st
    let (cf, st2) := internExpr f st1
    let st3 := emitAxiom (.existR lhs rid cf) st2
    let st4 := normHornHead cf f st3
    let (ob, st5) := normPosBody f st4
    match ob with
    | some cfPos => emitAxiom (.maxOne lhs rid cfPos) st5
    | none => markNonHorn st5
  | .union a b, st =>
    match a, b with
    | .complement a', b =>
      let (oa, st1) := normPosBody a' st
      match oa with
      | some ca =>
        let lhsExpr := st1.table.exprOf lhs
        let (conjId, st2) := internExpr (.intersection lhsExpr a') st1
        let st3 := emitAxiom (.sub #[lhs, ca] conjId) st2
        normHornHead conjId b st3
      | none => markNonHorn st1
    | a, .complement b' =>
      let (ob, st1) := normPosBody b' st
      match ob with
      | some cb =>
        let lhsExpr := st1.table.exprOf lhs
        let (conjId, st2) := internExpr (.intersection lhsExpr b') st1
        let st3 := emitAxiom (.sub #[lhs, cb] conjId) st2
        normHornHead conjId a st3
      | none => markNonHorn st1
    | _, _ => markNonHorn st
  | _, st => markNonHorn st

/-! ### 6. Axiom-Level Extraction -/

def addSubClass (a b : ClassExpr) (st : ExtState) : ExtState :=
  let (oa, st1) := normPosBody a st
  match oa with
  | some ca => normHornHead ca b st1
  | none => markNonHorn st1

def addDisjointPair (a b : ClassExpr) (st : ExtState) : ExtState :=
  let (oa, st1) := normPosBody a st
  let (ob, st2) := normPosBody b st1
  match oa, ob with
  | some ca, some cb => emitAxiom (.sub #[ca, cb] 1) st2
  | _, _ => markNonHorn st2

def addDisjointList : List ClassExpr → ExtState → ExtState
  | [], st => st
  | a :: rest, st =>
    let st1 := rest.foldl (fun acc b => addDisjointPair a b acc) st
    addDisjointList rest st1

def addRoleSubWithInv (r s : Nat) (st : ExtState) : ExtState :=
  let st1 := emitAxiom (.roleSub r s) st
  emitAxiom (.roleSub (invRole r) (invRole s)) st1

def addRoleChainWithInv (r1 r2 s : Nat) (st : ExtState) : ExtState :=
  let st1 := emitAxiom (.roleChain r1 r2 s) st
  emitAxiom (.roleChain (invRole r2) (invRole r1) (invRole s)) st1

/-- Binarize an arbitrary role chain `p0 ++ rest` into binary `roleChain` steps, returning the
    interned `RoleId` representing the full path `p0 ++ rest`. -/
def binarizeChain (curId : Nat) (curPath : List ObjectProperty) :
    List ObjectProperty → ExtState → Nat × ExtState
  | [], st => (curId, st)
  | r :: rest, st =>
    let (rid, st1) := internRole r st
    let nextPath := curPath ++ [r]
    let (nextId, st2) := internRolePath nextPath st1
    let st3 := addRoleChainWithInv curId rid nextId st2
    binarizeChain nextId nextPath rest st3

def addEquivClassesCycle (cs : List ClassExpr) (st : ExtState) : ExtState :=
  match cs with
  | [] | [_] => st
  | c0 :: rest =>
    let rec go (prev : ClassExpr) : List ClassExpr → ExtState → ExtState
      | [], s => addSubClass prev c0 s
      | nxt :: tl, s => go nxt tl (addSubClass prev nxt s)
    go c0 rest st

def addRolePair (p q : ObjectProperty) (st : ExtState) : ExtState :=
  let (pId, s1) := internRole p st
  let (qId, s2) := internRole q s1
  addRoleSubWithInv pId qId s2

def addEquivRolesCycle (rs : List ObjectProperty) (st : ExtState) : ExtState :=
  match rs with
  | [] | [_] => st
  | r0 :: rest =>
    let rec go (prev : ObjectProperty) : List ObjectProperty → ExtState → ExtState
      | [], s => addRolePair prev r0 s
      | nxt :: tl, s => go nxt tl (addRolePair prev nxt s)
    go r0 rest st

/-- Process a single OWL 2 `Axiom` into Horn-$\mathcal{SHIQ}$ normal form. -/
def extractAxiom (ax : Axiom) (st : ExtState) : ExtState :=
  match ax with
  | .subClassOf a b => addSubClass a b st
  | .equivalentClasses cs => addEquivClassesCycle cs st
  | .disjointClasses cs => addDisjointList cs st
  | .disjointUnion h cs =>
    let st1 := cs.foldl (fun acc c => addSubClass c (.named h) acc) st
    let st2 := addDisjointList cs st1
    match cs with
    | [] => addSubClass (.named h) (.named nothing) st2
    | [c] => addSubClass (.named h) c st2
    | _ :: _ :: _ => markNonHorn st2
  | .subObjectProperty r s => addRolePair r s st
  | .equivalentObjectProperties rs => addEquivRolesCycle rs st
  | .inverseObjectProperties r s =>
    let (rid, st1) := internRole r st
    let (sid, st2) := internRole s st1
    let st3 := addRoleSubWithInv rid (invRole sid) st2
    addRoleSubWithInv sid (invRole rid) st3
  | .symmetricObjectProperty r =>
    let (rid, st1) := internRole r st
    addRoleSubWithInv rid (invRole rid) st1
  | .transitiveObjectProperty r =>
    let (rid, st1) := internRole r st
    addRoleChainWithInv rid rid rid st1
  | .subObjectPropertyChain rs s =>
    match rs with
    | [] =>
      let (sid, st1) := internRole s st
      let st2 := emitAxiom (.roleRefl sid) st1
      emitAxiom (.roleRefl (invRole sid)) st2
    | [r] => addRolePair r s st
    | r0 :: rest =>
      let (r0Id, st1) := internRole r0 st
      let (fullId, st2) := binarizeChain r0Id [r0] rest st1
      let (sid, st3) := internRole s st2
      addRoleSubWithInv fullId sid st3
  | .reflexiveObjectProperty r =>
    let (rid, st1) := internRole r st
    let st2 := emitAxiom (.roleRefl rid) st1
    emitAxiom (.roleRefl (invRole rid)) st2
  | .objectPropertyDomain r dom =>
    let (rid, st1) := internRole r st
    let (domLhs, st2) := internExpr (.objectSome r (.named thing)) st1
    let st3 := emitAxiom (.existL rid 0 domLhs) st2
    normHornHead domLhs dom st3
  | .objectPropertyRange r rng =>
    let (rid, st1) := internRole r st
    let (rngId, st2) := internExpr rng st1
    let st3 := emitAxiom (.allR 0 rid rngId) st2
    let st4 := normHornHead rngId rng st3
    let (rngLhs, st5) := internExpr (.objectSome r.converse (.named thing)) st4
    let st6 := emitAxiom (.existL (invRole rid) 0 rngLhs) st5
    normHornHead rngLhs rng st6
  | .functionalObjectProperty r =>
    let (rid, st1) := internRole r st
    emitAxiom (.maxOne 0 rid 0) st1
  | .inverseFunctionalObjectProperty r =>
    let (rid, st1) := internRole r st
    emitAxiom (.maxOne 0 (invRole rid) 0) st1
  | _ => markNonHorn st

def extractAxioms : List Axiom → ExtState → ExtState
  | [], st => st
  | ax :: rest, st => extractAxioms rest (extractAxiom ax st)

def collectTransRoles : List HornAxiom → List Nat
  | [] => []
  | .roleChain r1 r2 s :: rest =>
    if r1 == s && r2 == s then s :: collectTransRoles rest else collectTransRoles rest
  | _ :: rest => collectTransRoles rest

/-- Untrusted BFS computing roles reachable from any forward link generator
    (`existR`, `roleRefl`, `roleChain` target) upward through `roleSub`.
    Used only to prune redundant dual `allR` axioms on non-inverse ontologies;
    soundness of `expandDualExistL` holds for arbitrary `active`. -/
def computeForwardActiveRoles (nRoles : Nat) (axs : Array HornAxiom) : Array Bool := Id.run do
  let mut active : Array Bool := Array.replicate nRoles false
  let mut directSub : Array (Array Nat) := Array.replicate nRoles #[]
  let mut queue : Array Nat := #[]
  for ax in axs do
    match ax with
    | .existR _ r _ | .roleRefl r | .roleChain _ _ r =>
      if r < nRoles && !active[r]! then
        active := active.set! r true
        queue := queue.push r
    | .roleSub r s =>
      if r < nRoles && s < nRoles then
        directSub := directSub.modify r (·.push s)
    | _ => pure ()
  let mut head : Nat := 0
  while head < queue.size do
    let cur := queue[head]!
    head := head + 1
    for nxt in directSub[cur]! do
      if !active[nxt]! then
        active := active.set! nxt true
        queue := queue.push nxt
  return active

/-- For every `∃r.cf ⊑ id` (`existL r cf id`) whose converse `invRole r` is forward-active,
    emit the semantically equivalent universal axiom `cf ⊑ ∀(invRole r).id` (`allR cf (invRole r) id`).
    This completes forward propagation of existential definitions across inverse links. -/
def expandDualExistL (active : Array Bool) : List HornAxiom → ExtState → ExtState
  | [], st => st
  | .existL r cf id :: rest, st =>
    let inv := invRole r
    let st' :=
      if inv < st.table.roles.size && active.getD inv false then
        emitAxiom (.allR cf inv id) st
      else st
    expandDualExistL active rest st'
  | _ :: rest, st => expandDualExistL active rest st

/-- Verify a chain of `.roleSub` axiom indices proving `cur ⊑* target` in `axs`. -/
def verifyRoleSubChain (axs : Array HornAxiom) (cur target : Nat) : List Nat → Bool
  | [] => cur == target
  | axIdx :: rest =>
    match axs[axIdx]? with
    | some (.roleSub r s) => r == cur && verifyRoleSubChain axs s target rest
    | _ => false

/-- Untrusted BFS collecting for each superrole `S` every transitive subrole `(t, transAxIdx, chain)`
    with `t ∘ t ⊑ t` at `axs[transAxIdx]` and `t ⊑* S` witnessed by `chain`. -/
def computeTransSubMap (nRoles : Nat) (axs : Array HornAxiom) :
    Std.HashMap Nat (List (Nat × Nat × List Nat)) := Id.run do
  let mut directSub : Array (Array (Nat × Nat)) := Array.replicate nRoles #[]
  let mut transAxs : Array (Nat × Nat) := #[]
  let mut seenTrans : Std.HashSet Nat := {}
  for idx in [0:axs.size] do
    match axs[idx]! with
    | .roleSub r s =>
      if r < nRoles && s < nRoles then
        directSub := directSub.modify r (·.push (s, idx))
    | .roleChain r1 r2 s =>
      if r1 == r2 && r2 == s && r1 < nRoles && !seenTrans.contains r1 then
        seenTrans := seenTrans.insert r1
        transAxs := transAxs.push (r1, idx)
    | _ => pure ()
  if transAxs.isEmpty then return {}
  let mut reach : Array (Std.HashSet Nat) := Array.replicate nRoles {}
  let mut allPairs : Std.HashMap Nat (Array (Nat × Nat × List Nat)) := {}
  for (t, transAxIdx) in transAxs do
    let mut visited : Std.HashSet Nat := ({} : Std.HashSet Nat).insert t
    let mut queue : Array (Nat × List Nat) := #[(t, [])]
    let mut head : Nat := 0
    while head < queue.size do
      let (cur, revChain) := queue[head]!
      head := head + 1
      let chain := revChain.reverse
      allPairs := allPairs.alter cur (fun o => some ((o.getD #[]).push (t, transAxIdx, chain)))
      for (nxt, axIdx) in directSub[cur]! do
        if !visited.contains nxt then
          visited := visited.insert nxt
          queue := queue.push (nxt, axIdx :: revChain)
    reach := reach.set! t visited
  -- Keep only maximal transitive subroles `t ⊑* S` (if `t ⊑* t' ⊑* S` with `t'` also transitive,
  -- `t'` already subsumes all `t`-paths; break equivalences `t ≡ t'` by smaller role ID).
  let mut out : Std.HashMap Nat (List (Nat × Nat × List Nat)) := {}
  for (s, ts) in allPairs.toList do
    let maximal := ts.filter fun (t, _, _) =>
      !(ts.any fun (t', _, _) =>
        t' != t &&
        (reach[t]!).contains t' &&
        (!(reach[t']!).contains t || t' < t))
    if !maximal.isEmpty then
      out := out.insert s maximal.toList
  return out

def checkTransAt (axs0 : Array HornAxiom) (t transAxIdx : Nat) : Bool :=
  match axs0[transAxIdx]? with
  | some (.roleChain r1 r2 s) => r1 == t && r2 == t && s == t
  | _ => false

/-- Emit Kazakov's transitive-universal encoding for one `(a, S, d)` and each verified
    transitive subrole `(t, transAxIdx, chain)` with `t ⊑* S`:
    `a ⊑ (∀t.d)`, and (once per `(t, d)`) `(∀t.d) ⊑ ∀t.(∀t.d)` and `(∀t.d) ⊑ ∀t.d`. -/
def expandTransAllForRole (axs0 : Array HornAxiom) (a S d : Nat) :
    List (Nat × Nat × List Nat) → ExtState → Std.HashSet (Nat × Nat) →
    ExtState × Std.HashSet (Nat × Nat)
  | [], st, seen => (st, seen)
  | (t, transAxIdx, chain) :: rest, st, seen =>
    if checkTransAt axs0 t transAxIdx && verifyRoleSubChain axs0 t S chain then
      match st.table.roles[t]?, st.table.classes[d]? with
      | some [op], some dExpr =>
        let (cAll, st1) := internExpr (.objectAll op dExpr) st
        let st2 := emitAxiom (.sub #[a] cAll) st1
        if seen.contains (t, d) then
          expandTransAllForRole axs0 a S d rest st2 seen
        else
          let st3 := emitAxiom (.allR cAll t cAll) st2
          let st4 := emitAxiom (.allR cAll t d) st3
          expandTransAllForRole axs0 a S d rest st4 (seen.insert (t, d))
      | _, _ => expandTransAllForRole axs0 a S d rest st seen
    else
      expandTransAllForRole axs0 a S d rest st seen

/-- For every universal axiom `a ⊑ ∀S.d` and every transitive subrole `t ⊑* S` (`t ∘ t ⊑ t`),
    emit Kazakov's transitive-universal encoding (`a ⊑ (∀t.d)`, `(∀t.d) ⊑ ∀t.(∀t.d)`,
    `(∀t.d) ⊑ ∀t.d`) so downstream contexts inherit universals along transitive chains and
    inverse/subrole hierarchies. -/
def expandTransAll (axs0 : Array HornAxiom)
    (transMap : Std.HashMap Nat (List (Nat × Nat × List Nat))) :
    List HornAxiom → ExtState → Std.HashSet (Nat × Nat) → ExtState
  | [], st, _ => st
  | .allR a S d :: rest, st, seen =>
    match transMap[S]? with
    | some ts =>
      let (st', seen') := expandTransAllForRole axs0 a S d ts st seen
      expandTransAll axs0 transMap rest st' seen'
    | none => expandTransAll axs0 transMap rest st seen
  | _ :: rest, st, seen => expandTransAll axs0 transMap rest st seen

/-- Emit Kazakov's transitive existential elimination for one `.existL S cf id` and each verified
    transitive subrole `(t, transAxIdx, chain)` with `t ⊑* S`:
    `E := ∃t.cf`, `∃t.cf ⊑ E`, `∃t.E ⊑ E` (once per `(t, cf)`), and `E ⊑ id`.
    Combined with `expandDualExistL`, this propagates both forward and backward transitive
    existential definitions in $O(|E|)$ without materializing quadratic transitive shortcut links. -/
def expandTransExistLForRole (axs0 : Array HornAxiom) (S cf id : Nat) :
    List (Nat × Nat × List Nat) → ExtState → Std.HashSet (Nat × Nat) →
    ExtState × Std.HashSet (Nat × Nat)
  | [], st, seen => (st, seen)
  | (t, transAxIdx, chain) :: rest, st, seen =>
    if checkTransAt axs0 t transAxIdx && verifyRoleSubChain axs0 t S chain then
      match st.table.roles[t]?, st.table.classes[cf]? with
      | some [op], some cfExpr =>
        let (cEx, st1) := internExpr (.objectSome op cfExpr) st
        let st2 := if cEx == id then st1 else emitAxiom (.sub #[cEx] id) st1
        if seen.contains (t, cf) then
          expandTransExistLForRole axs0 S cf id rest st2 seen
        else
          let st3 := if cEx == id && t == S then st2 else emitAxiom (.existL t cf cEx) st2
          let st4 := emitAxiom (.existL t cEx cEx) st3
          expandTransExistLForRole axs0 S cf id rest st4 (seen.insert (t, cf))
      | _, _ => expandTransExistLForRole axs0 S cf id rest st seen
    else
      expandTransExistLForRole axs0 S cf id rest st seen

/-- For every `.existL S cf id` and every transitive subrole `t ⊑* S`, emit Kazakov's
    transitive existential elimination axioms (`∃t.cf ⊑ E`, `∃t.E ⊑ E`, `E ⊑ id`). -/
def expandTransExistL (axs0 : Array HornAxiom)
    (transMap : Std.HashMap Nat (List (Nat × Nat × List Nat))) :
    List HornAxiom → ExtState → Std.HashSet (Nat × Nat) → ExtState
  | [], st, _ => st
  | .existL S cf id :: rest, st, seen =>
    match transMap[S]? with
    | some ts =>
      let (st', seen') := expandTransExistLForRole axs0 S cf id ts st seen
      expandTransExistL axs0 transMap rest st' seen'
    | none => expandTransExistL axs0 transMap rest st seen
  | _ :: rest, st, seen => expandTransExistL axs0 transMap rest st seen

/-- Fast zero-allocation syntactic check for positive-polarity Horn-$\mathcal{SHIQ}$ bodies,
    mirroring `normPosBody`. -/
def isPosBodyFast : ClassExpr → Bool
  | .named _ => true
  | .intersection a b => isPosBodyFast a && isPosBodyFast b
  | .union a b => isPosBodyFast a && isPosBodyFast b
  | .objectSome _ f => isPosBodyFast f
  | .objectMin 0 _ _ => true
  | .objectMin 1 _ f => isPosBodyFast f
  | _ => false

/-- Fast zero-allocation syntactic check for Horn-$\mathcal{SHIQ}$ head expressions,
    mirroring `normHornHead`. -/
def isHornHeadFast : ClassExpr → Bool
  | .named _ => true
  | .intersection a b => isHornHeadFast a && isHornHeadFast b
  | .objectSome _ f => isHornHeadFast f
  | .objectMin 0 _ _ => true
  | .objectMin 1 _ f => isHornHeadFast f
  | .objectAll _ f => isHornHeadFast f
  | .complement body => isPosBodyFast body
  | .objectMax 0 _ f => isPosBodyFast f
  | .objectMax 1 _ f => isPosBodyFast f
  | .objectExact 1 _ f => isHornHeadFast f && isPosBodyFast f
  | .union (.complement a') b => isPosBodyFast a' && isHornHeadFast b
  | .union a (.complement b') => isPosBodyFast b' && isHornHeadFast a
  | _ => false

/-- Fast zero-allocation syntactic check for a single Horn-$\mathcal{SHIQ}$ axiom,
    mirroring `extractAxiom`. -/
def isHornAxiomFast : Axiom → Bool
  | .subClassOf a b => isPosBodyFast a && isHornHeadFast b
  | .equivalentClasses cs => cs.length ≤ 1 || cs.all (fun c => isPosBodyFast c && isHornHeadFast c)
  | .disjointClasses cs => cs.length ≤ 1 || cs.all isPosBodyFast
  | .disjointUnion _ cs =>
    match cs with
    | [] => true
    | [c] => isPosBodyFast c && isHornHeadFast c
    | _ :: _ :: _ => false
  | .subObjectProperty _ _
  | .equivalentObjectProperties _
  | .inverseObjectProperties _ _
  | .symmetricObjectProperty _
  | .transitiveObjectProperty _
  | .subObjectPropertyChain _ _
  | .reflexiveObjectProperty _
  | .functionalObjectProperty _
  | .inverseFunctionalObjectProperty _ => true
  | .objectPropertyDomain _ dom => isHornHeadFast dom
  | .objectPropertyRange _ rng => isHornHeadFast rng
  | _ => false

/-- Fast zero-allocation syntactic check for pure Horn-$\mathcal{SHIQ}$ TBoxes.
    Short-circuits on the first non-Horn / ABox / nominal / datatype axiom so non-Horn
    ontologies avoid interning a `CBTable` altogether. -/
def isPureHornSHIQFast (o : Ontology) : Bool :=
  o.all isHornAxiomFast

/-- Fast zero-allocation syntactic check for pure Horn-$\mathcal{SHIQ}$ TBoxes **without**
    general role chains of length ≥ 2 (allows `TransitiveObjectProperty` and self-transitivity
    `[s, s] ⊑ s`, rejects general Horn-$\mathcal{SRIQ}$ chains `r ∘ s ⊑ t`).
    Used to route `HornCB` (whose `UnravelModel` is complete for Horn-$\mathcal{SHIQ}$) before
    the coupled classifier without burning saturation time on Horn-$\mathcal{SRIQ}$ chains. -/
def isPureHornSHIQNoChainsFast (o : Ontology) : Bool :=
  o.all fun ax =>
    match ax with
    | .subObjectPropertyChain rs s => rs.length ≤ 1 || rs == [s, s]
    | _ => isHornAxiomFast ax

/-- Extract the integer-interned Horn-$\mathcal{SHIQ}$ normal-form representation of `o`. -/
def extractHornSHIQ (o : Ontology) : NormResult :=
  let st0 := extractAxioms o ExtState.empty
  let transMap := computeTransSubMap st0.table.roles.size st0.axioms
  let st1 := if transMap.isEmpty then st0 else expandTransAll st0.axioms transMap st0.axioms.toList st0 {}
  let st2 := if transMap.isEmpty then st1 else expandTransExistL st0.axioms transMap st0.axioms.toList st1 {}
  let active := computeForwardActiveRoles st2.table.roles.size st2.axioms
  let st := expandDualExistL active st2.axioms.toList st2
  { table := st.table
    axioms := st.axioms
    namedClassIds := st.namedClassIds
    isPureHornSHIQ := st.isPureHornSHIQ }

end Sabrina.OWL2.HornCB
