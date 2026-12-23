import Sabrina.Services.ABox.Materialize
import Sabrina.Procedures.Classification.CoupledClassifier

/-!
# Materialization by the saturation-coupled classifier (`CoupledMaterialize`)

Materializes an ontology with **one** `classifyCoupled` call instead of one tableau run per
candidate axiom (`Materialize.materializeWith`, which this file leaves untouched).

Every query becomes a subsumption between fresh class names `nm k` (prefix
`urn:sabrina:coupledmat:`) added to the ontology by definitions:

| query                | fresh definition                    | subsumption          |
|----------------------|-------------------------------------|----------------------|
| `C(a)`               | `N_a ≡ {a}`                         | `N_a ⊑ C`            |
| `a = b`              | `N_a ≡ {a}`, `N_b ≡ {b}`            | `N_a ⊑ N_b`          |
| `r ⊑ s`              | `P_r ≡ ∃r.A`, `P_s ≡ ∃s.A`, `A` fresh | `P_r ⊑ P_s`        |
| `r(a,b)`             | `∃r.N_b ⊑ E_{r,b}`                  | `N_a ⊑ E_{r,b}`      |
| `dp(a,v)`            | `∃dp.{v} ⊑ V_{dp,v}`                | `N_a ⊑ V_{dp,v}`     |

The fresh names are a conservative extension (`withDefs`: reinterpret every fresh name by
its definition), so each subsumption is entailed by the extended ontology iff the original
query is entailed by `o`. `classifyCoupled_sound_complete` then gives soundness **and**
completeness of every output category (`coupledMatCore_sound_complete`). Property assertions are
decided exactly for every candidate pair `(r, b)` / `(dp, v)` handed in; the wrapper builds
these candidates from the told role/data-property closure.
-/

namespace Sabrina.OWL2.CoupledMaterialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.RoleAbsorption
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery (axiomAnonDocs classAnonDocs indAnonDocs)

/-! ### 1. Fresh names -/

def pre : String := "urn:sabrina:coupledmat:"

def nm (k : Nat) : IRI := pre ++ Nat.repr k

/-! ### 2. Definitions of fresh names -/

inductive Def where
  | ind (a : IRI)
  | prop (r : IRI)
  | objVal (r : IRI) (kb : Nat) (b : IRI)
  | dataVal (dp : IRI) (l : Literal)
  /-- Completeness check: an edge to `b` along one of `rs`. -/
  | objOut (rs : List IRI) (kb : Nat) (b : IRI)
  /-- Completeness check: a `dp` value outside `ls`. -/
  | dataOut (dp : IRI) (ls : List Literal)
  deriving Inhabited

/-- The union of a list of class expressions, with no extra disjunct for a single one. -/
def uniteNE : List ClassExpr → ClassExpr
  | [] => .oneOf []
  | [c] => c
  | c :: cs => .union c (uniteNE cs)

/-- Data range outside `ls`: `rdfs:Literal` when `ls` is empty, `¬{ls}` otherwise. -/
def dataOutRange (ls : List Literal) : DataRange :=
  if ls.isEmpty then .datatype literalDatatype else .complement (.oneOf ls)

/-- The class expression a fresh name is interpreted as. -/
def Def.sem : Def → ClassExpr
  | .ind a => .oneOf [.named a]
  | .prop r => .objectSome (.named r) (.named (nm 0))
  | .objVal r _ b => .objectSome (.named r) (.oneOf [.named b])
  | .dataVal dp l => .dataValue dp l
  | .objOut rs _ b => uniteNE (rs.map fun r => .objectSome (.named r) (.oneOf [.named b]))
  | .dataOut dp ls => .dataSome dp (dataOutRange ls)

/-- The axiom introducing the fresh name `nm k`. -/
def Def.ax (k : Nat) : Def → Axiom
  | .ind a => .equivalentClasses [.named (nm k), .oneOf [.named a]]
  | .prop r => .equivalentClasses [.named (nm k), .objectSome (.named r) (.named (nm 0))]
  | .objVal r kb _ => .subClassOf (.objectSome (.named r) (.named (nm kb))) (.named (nm k))
  | .dataVal dp l => .subClassOf (.dataValue dp l) (.named (nm k))
  | .objOut rs kb _ =>
    .subClassOf (uniteNE (rs.map fun r => .objectSome (.named r) (.named (nm kb)))) (.named (nm k))
  | .dataOut dp ls => .subClassOf (.dataSome dp (dataOutRange ls)) (.named (nm k))

def defAxioms : List Def → Nat → List Axiom
  | [], _ => []
  | d :: ds, k => d.ax k :: defAxioms ds (k + 1)

def lookupDef : List Def → Nat → IRI → Option Def
  | [], _, _ => none
  | d :: ds, k, c => if nm k == c then some d else lookupDef ds (k + 1) c

section Transfer

variable {D : DatatypeMap}

/-- Reinterpret every class `c` with `P c = some e` as `e` (evaluated in `j`). -/
abbrev withDefs (j : Interpretation D) (P : IRI → Option ClassExpr) : Interpretation D :=
  { j with
    classes := fun c x =>
      if (c == thing || c == nothing) = true then j.classes c x
      else match P c with
        | some e => classHolds j x e
        | none => j.classes c x
    thingExt := fun x => by simp [j.thingExt x]
    nothingExt := fun x => by simp [j.nothingExt x] }

/-- `e` mentions no reinterpreted class. -/
def ExFree (P : IRI → Option ClassExpr) (e : ClassExpr) : Prop :=
  ∀ X, exprUsesClass X e = true → P X = none

/-- `ax` mentions no reinterpreted class. -/
def AxFree (P : IRI → Option ClassExpr) (ax : Axiom) : Prop :=
  ∀ X, axiomUsesClass X ax = true → P X = none

variable (j : Interpretation D) (P : IRI → Option ClassExpr)

end Transfer

/-! ### 5. The extended ontology and its reductions -/

/-- Interpretation of fresh names: position `i` of `ds` is the name `nm (1 + i)`. -/
def defP (ds : List Def) : IRI → Option ClassExpr := fun c => (lookupDef ds 1 c).map Def.sem

/-- Every `objVal` entry points at the position of an `ind` entry for its value. -/
def WFDefs (ds : List Def) : Prop :=
  ∀ (i : Nat) (r : IRI) (kb : Nat) (b : IRI), ds[i]? = some (Def.objVal r kb b) → ∃ i', kb = 1 + i' ∧ ds[i']? = some (Def.ind b)

/-- Side conditions making the fresh names conservative over `o`. -/
structure Fresh (o : Ontology) (ds : List Def) : Prop where
  ont : ∀ ax ∈ o, axiomUsesPrefix pre ax = false
  thing : thing.startsWith pre = false
  nothing : nothing.startsWith pre = false
  wf : WFDefs ds
  wfOut : ∀ (i : Nat) (rs : List IRI) (kb : Nat) (b : IRI), ds[i]? = some (Def.objOut rs kb b) →
    ∃ i', kb = 1 + i' ∧ ds[i']? = some (Def.ind b)

/-! ### 5b. Fresh super-properties

A fresh object property `rnm k` (prefix `urn:sabrina:coupledmat-role:`) is a super-property of
each property of group `k` (`roleAxioms`). Reading it as the union of its group (`withRoles`) leaves
every axiom without such a name unchanged, so the role axioms are a conservative extension
(`entails_roleExt_iff`, `sat_roleExt_iff`). -/

def rpre : String := "urn:sabrina:coupledmat-role:"

def rnm (k : Nat) : IRI := rpre ++ Nat.repr k

def opName : ObjectProperty → IRI
  | .named r => r
  | .inverse r => r

/-- Object-property names occurring in a class expression. -/
def exprRoleNames : ClassExpr → List IRI
  | .complement a => exprRoleNames a
  | .intersection a b | .union a b => exprRoleNames a ++ exprRoleNames b
  | .objectSome r a | .objectAll r a | .objectMin _ r a | .objectMax _ r a | .objectExact _ r a =>
    opName r :: exprRoleNames a
  | .objectValue r _ | .objectSelf r => [opName r]
  | _ => []

/-- Object-property names occurring in an axiom. -/
def axiomRoleNames : Axiom → List IRI
  | .subClassOf a b => exprRoleNames a ++ exprRoleNames b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap exprRoleNames
  | .subObjectProperty r s | .inverseObjectProperties r s => [opName r, opName s]
  | .subObjectPropertyChain rs s => opName s :: rs.map opName
  | .equivalentObjectProperties rs | .disjointObjectProperties rs => rs.map opName
  | .objectPropertyDomain r c | .objectPropertyRange r c => opName r :: exprRoleNames c
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r | .reflexiveObjectProperty r
  | .irreflexiveObjectProperty r | .symmetricObjectProperty r | .asymmetricObjectProperty r
  | .transitiveObjectProperty r => [opName r]
  | .dataPropertyDomain _ c | .classAssertion c _ => exprRoleNames c
  | .hasKey c os _ => exprRoleNames c ++ os.map opName
  | .objectAssertion r _ _ | .negativeObjectAssertion r _ _ => [opName r]
  | _ => []

/-- Reinterpret every name `n` with `P n = some rs` as the union of `rs`. -/
abbrev withRoles {D : DatatypeMap} (i : Interpretation D) (P : IRI → Option (List IRI))
    (htop : P topObjectProperty = none) (hbot : P bottomObjectProperty = none) : Interpretation D :=
  { i with
    objectProperties := fun r x y => match P r with
      | some rs => ∃ s ∈ rs, i.objectProperties s x y
      | none => i.objectProperties r x y
    topObjectExt := fun x y => by simp only [htop]; exact i.topObjectExt x y
    bottomObjectExt := fun x y => by simp only [hbot]; exact i.bottomObjectExt x y }

/-- Each property of group `k` is a sub-property of `rnm k`. -/
def roleAxioms (groups : List (List IRI)) : List Axiom :=
  groups.zipIdx.flatMap fun (rs, k) => rs.map fun r => .subObjectProperty (.named r) (.named (rnm k))

/-- The group a fresh name stands for. -/
def groupP (groups : List (List IRI)) (n : IRI) : Option (List IRI) :=
  (groups.zipIdx.find? fun p => rnm p.2 == n).map (·.1)

/-- Guards: no fresh role name in `o` or the groups, and none among the reserved properties. -/
def roleGuards (o : Ontology) (groups : List (List IRI)) : Bool :=
  o.all (fun ax => (axiomRoleNames ax).all fun n => !n.startsWith rpre) &&
  groups.all (fun rs => rs.all fun r => !r.startsWith rpre) &&
  !topObjectProperty.startsWith rpre && !bottomObjectProperty.startsWith rpre

/-! ### 6. The materializer core (`coupledMatCore`) -/

structure CoupledMatOut where
  consistent : Bool
  subsumptions : List (IRI × IRI)
  unsatisfiable : List IRI
  /-- `(individual, class)` -/
  types : List (IRI × IRI)
  sameAs : List (IRI × IRI)
  subProps : List (IRI × IRI)
  /-- `(role, subject, object)` -/
  objAsserts : List (IRI × IRI × IRI)
  /-- `(data property, subject, literal)` -/
  dataAsserts : List (IRI × IRI × Literal)
  /-- `(a, b)`: `a` has an entailed edge to `b` along a property of the check for `b`. -/
  objOpen : List (IRI × IRI) := []
  /-- `(a, dp)`: `a` has an entailed `dp` value outside the values checked for `dp`. -/
  dataOpen : List (IRI × IRI) := []
  deriving Inhabited

/-- Position of each individual (any position, if repeated). -/
def indIndex (inds : List IRI) : Std.HashMap IRI Nat :=
  inds.zipIdx.foldl (fun m p => m.insert p.1 p.2) {}

def buildDefs (inds props : List IRI) (objCands : List (IRI × IRI))
    (dataCands : List (IRI × Literal)) (outs : List (List IRI × IRI) := [])
    (dataOuts : List (IRI × List Literal) := []) : List Def :=
  let idx := indIndex inds
  inds.map Def.ind ++ props.map Def.prop ++
  objCands.filterMap (fun rb => (idx[rb.2]?).map fun i => Def.objVal rb.1 (1 + i) rb.2) ++
  dataCands.map (fun dl => Def.dataVal dl.1 dl.2) ++
  outs.filterMap (fun rb => if rb.1.isEmpty then none else (idx[rb.2]?).map fun i => Def.objOut rb.1 (1 + i) rb.2) ++
  dataOuts.map (fun dl => Def.dataOut dl.1 dl.2)

def checkWF (ds : List Def) : Bool :=
  let arr := ds.toArray
  ds.all fun d => match d with
    | .objVal _ kb b | .objOut _ kb b => decide (1 ≤ kb) && (match arr[kb - 1]? with
        | some (.ind b') => b' == b
        | _ => false)
    | _ => true

def posMap (n : Nat) : Std.HashMap IRI Nat :=
  (List.range n).foldl (fun m i => m.insert (nm (1 + i)) i) {}

def decode (pm : Std.HashMap IRI Nat) (arr : Array Def) (X : IRI) : Option Def :=
  match pm[X]? with
  | some i => if nm (1 + i) == X then arr[i]? else none
  | none => none

def typeOf (cs : Std.HashSet IRI) : Option Def → IRI → Option (IRI × IRI)
  | some (.ind a), Y => if cs.contains Y then some (a, Y) else none
  | _, _ => none

def sameOf : Option Def → Option Def → Option (IRI × IRI)
  | some (.ind a), some (.ind b) => if a == b then none else some (a, b)
  | _, _ => none

def subPropOf : Option Def → Option Def → Option (IRI × IRI)
  | some (.prop r), some (.prop s) => if r == s then none else some (r, s)
  | _, _ => none

def objOf : Option Def → Option Def → Option (IRI × IRI × IRI)
  | some (.ind a), some (.objVal r _ b) => some (r, a, b)
  | _, _ => none

def dataOf : Option Def → Option Def → Option (IRI × IRI × Literal)
  | some (.ind a), some (.dataVal dp l) => some (dp, a, l)
  | _, _ => none

def objOutOf : Option Def → Option Def → Option (IRI × IRI)
  | some (.ind a), some (.objOut _ _ b) => some (a, b)
  | _, _ => none

def dataOutOf : Option Def → Option Def → Option (IRI × IRI)
  | some (.ind a), some (.dataOut dp _) => some (a, dp)
  | _, _ => none

/-- Guards that make the fresh names conservative and the decoding total. -/
def guards (o : Ontology) (classes inds : List IRI) (objCands : List (IRI × IRI)) (ds : List Def)
    (outs : List (List IRI × IRI) := []) : Bool :=
  let pm := posMap ds.length
  let indsSet := Std.HashSet.ofList inds
  let idx := indIndex inds
  o.all (fun ax => !axiomUsesPrefix pre ax) && !thing.startsWith pre && !nothing.startsWith pre &&
  classes.all (fun c => !c.startsWith pre) && checkWF ds &&
  (List.range ds.length).all (fun i => pm[nm (1 + i)]? == some i) &&
  objCands.all (fun rb => !indsSet.contains rb.2 || (idx[rb.2]?).isSome) &&
  outs.all (fun rb => !indsSet.contains rb.2 || (idx[rb.2]?).isSome)

/-- Materialize with one `classifyCoupled` call over `o` plus fresh definitions. `none` when the
    guards fail or `classifyCoupled` cannot certify the extended ontology. -/
def coupledMatCore (o : Ontology) (classes inds props : List IRI) (objCands : List (IRI × IRI))
    (dataCands : List (IRI × Literal)) (numWorkers : Nat := 8)
    (params : SatGraph.Coupled.CoupledParams := {}) (outs : List (List IRI × IRI) := [])
    (dataOuts : List (IRI × List Literal) := []) : Option CoupledMatOut :=
  let ds := buildDefs inds props objCands dataCands outs dataOuts
  if guards o classes inds objCands ds outs then
    let names := classes ++ (List.range ds.length).map (fun i => nm (1 + i))
    match classifyCoupledTraced (defAxioms ds 1 ++ o) names numWorkers params with
    | none => none
    | some h =>
      if h.consistent then
        let cs := Std.HashSet.ofList classes
        let dec := decode (posMap ds.length) ds.toArray
        some {
          consistent := true
          subsumptions := h.subsumptions.filter fun p => cs.contains p.1 && cs.contains p.2
          unsatisfiable := h.unsatisfiable.filter fun c => cs.contains c
          types := h.subsumptions.filterMap fun p => typeOf cs (dec p.1) p.2
          sameAs := h.subsumptions.filterMap fun p => sameOf (dec p.1) (dec p.2)
          subProps := h.subsumptions.filterMap fun p => subPropOf (dec p.1) (dec p.2)
          objAsserts := h.subsumptions.filterMap fun p => objOf (dec p.1) (dec p.2)
          dataAsserts := h.subsumptions.filterMap fun p => dataOf (dec p.1) (dec p.2)
          objOpen := h.subsumptions.filterMap fun p => objOutOf (dec p.1) (dec p.2)
          dataOpen := h.subsumptions.filterMap fun p => dataOutOf (dec p.1) (dec p.2)
        }
      else
        some { consistent := false, subsumptions := [], unsatisfiable := [], types := [],
               sameAs := [], subProps := [], objAsserts := [], dataAsserts := [] }
  else none

/-! ### 8. Told-closure candidates for property assertions (untrusted) -/

/-- Oriented role `(iri, inverted?)`. -/
private def orient : ObjectProperty → IRI × Bool
  | .named r => (r, false)
  | .inverse r => (r, true)

private def flipO (x : IRI × Bool) : IRI × Bool := (x.1, !x.2)

private def pushEdge (m : Std.HashMap (IRI × Bool) (Array (IRI × Bool))) (x y : IRI × Bool) :
    Std.HashMap (IRI × Bool) (Array (IRI × Bool)) :=
  let m := m.alter x fun o => some ((o.getD #[]).push y)
  m.alter (flipO x) fun o => some ((o.getD #[]).push (flipO y))

/-- Told super-role edges, closed under inversion. -/
private def roleEdges (o : Ontology) : Std.HashMap (IRI × Bool) (Array (IRI × Bool)) := Id.run do
  let mut m : Std.HashMap (IRI × Bool) (Array (IRI × Bool)) := {}
  for ax in o do
    match ax with
    | .subObjectProperty a b => m := pushEdge m (orient a) (orient b)
    | .subObjectPropertyChain [a] b => m := pushEdge m (orient a) (orient b)
    | .equivalentObjectProperties rs =>
      for a in rs do
        for b in rs do
          if a != b then m := pushEdge m (orient a) (orient b)
    | .inverseObjectProperties a b =>
      m := pushEdge m (orient a) (flipO (orient b))
      m := pushEdge m (flipO (orient b)) (orient a)
    | .symmetricObjectProperty r =>
      m := pushEdge m (orient r) (flipO (orient r))
    | _ => pure ()
  return m

/-- Nominals at the boolean top level of a filler. -/
private def topNominals : ClassExpr → List IRI
  | .oneOf is => is.filterMap fun | .named a => some a | _ => none
  | .intersection a b | .union a b => topNominals a ++ topNominals b
  | _ => []

/-- Facts `(ρ, x?, y)`: `ρ(x, y)` with `x` named (`some`) or unknown (`none`). -/
private partial def exprFacts : ClassExpr → List ((IRI × Bool) × Option IRI × IRI)
  | .objectValue r b => match b with
    | .named b => [(orient r, none, b)]
    | _ => []
  | .objectSome r f | .objectAll r f | .objectMin _ r f | .objectMax _ r f | .objectExact _ r f =>
    (topNominals f).map (fun b => (orient r, none, b)) ++ exprFacts f
  | .complement a => exprFacts a
  | .intersection a b | .union a b => exprFacts a ++ exprFacts b
  | _ => []

private def axiomExprs : Axiom → List ClassExpr
  | .subClassOf a b => [a, b]
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .hasKey c _ _ | .classAssertion c _ => [c]
  | _ => []

private partial def selfRoles : ClassExpr → List (IRI × Bool)
  | .objectSelf r => [orient r]
  | .objectSome _ f | .objectAll _ f | .objectMin _ _ f | .objectMax _ _ f | .objectExact _ _ f
  | .complement f => selfRoles f
  | .intersection a b | .union a b => selfRoles a ++ selfRoles b
  | _ => []

/-- Candidate pairs `(r, b)`: `b` may be an `r`-successor of a named individual according to
    the told role closure of assertions, nominals, self restrictions, and chains. -/
def objCandidates (o : Ontology) (inds props : List IRI) : List (IRI × IRI) := Id.run do
  let edges := roleEdges o
  let chains : List (List (IRI × Bool) × (IRI × Bool)) := o.filterMap fun
    | .subObjectPropertyChain body s => if body.length ≥ 2 then some (body.map orient, orient s) else none
    | _ => none
  -- seeds `(ρ, b)`: `ρ(?, b)`
  let mut seeds : Array ((IRI × Bool) × IRI) := #[]
  for ax in o do
    match ax with
    | .objectAssertion r (.named x) (.named y) =>
      seeds := seeds.push (orient r, y) |>.push (flipO (orient r), x)
    | _ => pure ()
    for e in axiomExprs ax do
      for (ρ, x?, b) in exprFacts e do
        seeds := seeds.push (ρ, b)
        match x? with
        | some x => seeds := seeds.push (flipO ρ, x)
        | none => for a in inds do seeds := seeds.push (flipO ρ, a)
      for ρ in selfRoles e do
        for a in inds do seeds := seeds.push (ρ, a) |>.push (flipO ρ, a)
  -- sameIndividuals groups
  let sameOfInd : Std.HashMap IRI (List IRI) := Id.run do
    let mut m : Std.HashMap IRI (List IRI) := {}
    for ax in o do
      if let .sameIndividuals is := ax then
        let names := is.filterMap fun | .named a => some a | _ => none
        for a in names do m := m.insert a (names ++ m.getD a [])
    return m
  let mut seen : Std.HashSet ((IRI × Bool) × IRI) := {}
  let mut queue : Array ((IRI × Bool) × IRI) := #[]
  for s0 in seeds do
    if !seen.contains s0 then
      seen := seen.insert s0; queue := queue.push s0
  let mut qi := 0
  let mut rounds := 0
  while true do
    while qi < queue.size do
      let (ρ, b) := queue[qi]!
      qi := qi + 1
      let mut nexts : Array ((IRI × Bool) × IRI) := (edges.getD ρ #[]).map (·, b)
      for c in sameOfInd.getD b [] do nexts := nexts.push (ρ, c)
      for nx in nexts do
        if !seen.contains nx then
          seen := seen.insert nx; queue := queue.push nx
    -- chains: last body role reaches `b` ⇒ the chain's super role reaches `b`
    let mut added := false
    for (body, sup) in chains do
      match body.getLast? with
      | some last =>
        for (ρ, b) in queue do
          if ρ == last && !seen.contains (sup, b) then
            seen := seen.insert (sup, b); queue := queue.push (sup, b); added := true
      | none => pure ()
      match body.head? with
      | some first =>
        for (ρ, b) in queue do
          if ρ == flipO first && !seen.contains (flipO sup, b) then
            seen := seen.insert (flipO sup, b); queue := queue.push (flipO sup, b); added := true
      | none => pure ()
    rounds := rounds + 1
    if !added || rounds > props.length + 1 then break
  let propSet := Std.HashSet.ofList props
  let mut out : Array (IRI × IRI) := #[]
  for (ρ, b) in queue do
    if !ρ.2 && propSet.contains ρ.1 then out := out.push (ρ.1, b)
  return out.toList

/-- Candidate pairs `(dp, v)` from data assertions and `DataHasValue`, closed under told
    super-data-properties. -/
def dataCandidates (o : Ontology) : List (IRI × Literal) := Id.run do
  let mut sup : Std.HashMap IRI (Array IRI) := {}
  for ax in o do
    match ax with
    | .subDataProperty a b => sup := sup.alter a fun x => some ((x.getD #[]).push b)
    | .equivalentDataProperties rs =>
      for a in rs do
        for b in rs do
          if a != b then sup := sup.alter a fun x => some ((x.getD #[]).push b)
    | _ => pure ()
  let rec vals : ClassExpr → List (IRI × Literal)
    | .dataValue dp l => [(dp, l)]
    | .complement a => vals a
    | .intersection a b | .union a b => vals a ++ vals b
    | .objectSome _ f | .objectAll _ f | .objectMin _ _ f | .objectMax _ _ f | .objectExact _ _ f => vals f
    | _ => []
  let mut seeds : Array (IRI × Literal) := #[]
  for ax in o do
    match ax with
    | .dataAssertion dp (.named _) l => seeds := seeds.push (dp, l)
    | _ => pure ()
    for e in axiomExprs ax do
      for v in vals e do seeds := seeds.push v
  let mut seen : Std.HashSet (IRI × String × IRI) := {}
  let mut out : Array (IRI × Literal) := #[]
  let mut queue := seeds
  let mut qi := 0
  while qi < queue.size do
    let some (dp, l) := queue[qi]? | break
    qi := qi + 1
    if dp != topDataProperty && !seen.contains (dp, l.lexical, l.datatype) then
      seen := seen.insert (dp, l.lexical, l.datatype)
      out := out.push (dp, l)
      for s in sup.getD dp #[] do queue := queue.push (s, l)
  return out.toList

open Sabrina.OWL2.Materialize (MaterializeOptions MaterializeResult)

/-- Direct pairs among `subs`: `(a, b)` with no strictly-between class. Untrusted (guarded). -/
def directPairs (subs : List (IRI × IRI)) (subsSet : Std.HashSet (IRI × IRI)) : List (IRI × IRI) :=
  let supers : Std.HashMap IRI (Array IRI) :=
    subs.foldl (fun acc p => if p.1 == p.2 then acc else acc.alter p.1 fun o => some ((o.getD #[]).push p.2)) {}
  supers.toList.flatMap fun (a, ss) =>
    let strict := ss.filter fun b => !subsSet.contains (b, a)
    (strict.filter fun b => !strict.any fun c => c != b && subsSet.contains (c, b) && !subsSet.contains (b, c)).toList.map (a, ·)

/-- Groups of mutually subsuming classes. Untrusted (guarded). -/
def eqGroups (subs : List (IRI × IRI)) (subsSet : Std.HashSet (IRI × IRI))
    (unsSet : Std.HashSet IRI) : List (List IRI) :=
  let supers : Std.HashMap IRI (Array IRI) :=
    subs.foldl (fun acc p => acc.alter p.1 fun o => some ((o.getD #[]).push p.2)) {}
  supers.toList.filterMap fun (a, ss) =>
    if unsSet.contains a then none else
    let g := ss.filter fun b => b != a && subsSet.contains (b, a)
    if g.size ≥ 1 && g.all (fun b => decide (a < b)) then some (a :: g.toList) else none

/-- Direct types per individual. Untrusted (guarded). -/
def directTypePairs (types : List (IRI × IRI)) (subsSet : Std.HashSet (IRI × IRI)) :
    List (IRI × IRI) :=
  let byInd : Std.HashMap IRI (Array IRI) :=
    types.foldl (fun acc p => acc.alter p.1 fun o => some ((o.getD #[]).push p.2)) {}
  byInd.toList.flatMap fun (a, cs) =>
    (cs.filter fun c => !cs.any fun d => d != c && subsSet.contains (d, c) && !subsSet.contains (c, d)).toList.map (a, ·)

/-- Inferred axioms of each requested category. -/
def rawInferred (m : CoupledMatOut) (opts : MaterializeOptions) : List Axiom :=
  let subsSet := Std.HashSet.ofList m.subsumptions
  let typesSet := Std.HashSet.ofList m.types
  let unsSet := Std.HashSet.ofList m.unsatisfiable
  let sub : List Axiom :=
    if opts.includeAllSubClass then
      m.subsumptions.filterMap fun p => if p.1 == p.2 then none else some (.subClassOf (.named p.1) (.named p.2))
    else if opts.includeDirectSubClass then
      (directPairs m.subsumptions subsSet).filterMap fun p =>
        if subsSet.contains p then some (.subClassOf (.named p.1) (.named p.2)) else none
    else []
  let eqs : List Axiom :=
    if opts.includeEquivalentClasses then
      (eqGroups m.subsumptions subsSet unsSet).filterMap fun g =>
        if g.all (fun a => g.all fun b => a == b || subsSet.contains (a, b)) then
          some (.equivalentClasses (g.map .named)) else none
    else []
  let uns : List Axiom :=
    if opts.includeUnsatisfiable then m.unsatisfiable.map fun c => .subClassOf (.named c) (.named nothing)
    else []
  let tys : List Axiom :=
    if opts.includeAllTypes then m.types.map fun p => .classAssertion (.named p.2) (.named p.1)
    else if opts.includeDirectTypes then
      (directTypePairs m.types subsSet).filterMap fun p =>
        if typesSet.contains p then some (.classAssertion (.named p.2) (.named p.1)) else none
    else []
  let sps : List Axiom :=
    if opts.includeSubObjectProperties then m.subProps.map fun p => .subObjectProperty (.named p.1) (.named p.2)
    else []
  let oas : List Axiom :=
    if opts.includeObjectPropertyAssertions then
      m.objAsserts.map fun t => .objectAssertion (.named t.1) (.named t.2.1) (.named t.2.2)
    else []
  let das : List Axiom :=
    if opts.includeDataPropertyAssertions then m.dataAsserts.map fun t => .dataAssertion t.1 (.named t.2.1) t.2.2
    else []
  let sames : List Axiom :=
    if opts.includeSameIndividuals then
      m.sameAs.filterMap fun p => if decide (p.1 < p.2) then some (.sameIndividuals [.named p.1, .named p.2]) else none
    else []
  sub ++ eqs ++ uns ++ tys ++ sps ++ oas ++ das ++ sames

/-! ### 9b. Coverage check and repair of the direct filters

The direct filters above are untrusted. `rawComplete` checks that every pair of the core's exact
closure follows from the written axioms (a written pair, an equivalence, an unsatisfiable class, or a
written pair to a class of smaller `rank` that covers the rest), and writes the pairs that do not.
So the output entails the whole closure (`rawComplete_covers`), whatever the filters drop. -/

-- `subPairsOf` … `typeMissingFrom` are defined in `Materialize.lean` (same namespace).

def covS (m : CoupledMatOut) : Std.HashSet (IRI × IRI) := Std.HashSet.ofList m.subsumptions

def covRank (m : CoupledMatOut) (c : IRI) : Nat := (rankMap m.subsumptions).getD c 0

def subMissing (m : CoupledMatOut) (opts : MaterializeOptions) (raw : List Axiom) : List Axiom :=
  if wantSub opts then
    let S := covS m
    let W := covW raw
    let Wsup := covWsup raw
    let U := covU raw
    let rm := rankMap m.subsumptions
    m.subsumptions.filterMap fun p =>
      if subOk S W Wsup U (fun c => rm.getD c 0) p.1 p.2 then none
      else some (.subClassOf (.named p.1) (.named p.2))
  else []

def typeMissing (m : CoupledMatOut) (opts : MaterializeOptions) (raw : List Axiom) : List Axiom :=
  if wantTypes opts then
    let S := covS m
    let T := covT raw
    let Tsup := covTsup raw
    let useS := wantSub opts
    m.types.filterMap fun p =>
      if typeOk useS S T Tsup p.1 p.2 then none
      else some (.classAssertion (.named p.2) (.named p.1))
  else []

def sameMissing (m : CoupledMatOut) (opts : MaterializeOptions) (raw : List Axiom) : List Axiom :=
  if opts.includeSameIndividuals then
    let Q := covQ raw
    m.sameAs.filterMap fun p =>
      if sameOk Q p.1 p.2 then none else some (.sameIndividuals [.named p.1, .named p.2])
  else []

/-- The axioms the coverage check finds missing from `raw`. -/
def repairs (m : CoupledMatOut) (opts : MaterializeOptions) (raw : List Axiom) : List Axiom :=
  subMissing m opts raw ++ typeMissing m opts raw ++ sameMissing m opts raw

/-- `rawInferred` plus the repairs of its coverage check. -/
def rawComplete (m : CoupledMatOut) (opts : MaterializeOptions) : List Axiom :=
  let raw := rawInferred m opts
  raw ++ repairs m opts raw

/-- Keep the first occurrence of each axiom (keyed by its rendering). -/
def dedupStep (key : Axiom → String) (st : Std.HashMap String (List Axiom) × Array Axiom) (ax : Axiom) :
    Std.HashMap String (List Axiom) × Array Axiom :=
  if (st.1.getD (key ax) []).contains ax then st
  else (st.1.insert (key ax) (ax :: st.1.getD (key ax) []), st.2.push ax)

def dedupBy (key : Axiom → String) (raw : List Axiom) : List Axiom :=
  (raw.foldl (dedupStep key) ({}, #[])).2.toList

def assertedStep (m : Std.HashMap String (List Axiom)) (a : Axiom) : Std.HashMap String (List Axiom) :=
  m.insert (FunctionalSyntax.renderAxiom a) (a :: m.getD (FunctionalSyntax.renderAxiom a) [])

def assertedIndex (o : Ontology) : Std.HashMap String (List Axiom) :=
  o.foldl assertedStep {}

/-! ### 9. Completeness checks around the candidates -/

/-- Groups of the aligned power-of-two blocks (size ≥ 2) of `props`, keyed by `(start, size)`. -/
def roleGroupsKeyed (props : List IRI) : List ((Nat × Nat) × List IRI) :=
  let arr := props.toArray
  let n := arr.size
  (List.range (Nat.log2 n)).flatMap fun e =>
    let sz := 2 ^ (e + 1)
    (List.range (n / sz)).map fun j => ((j * sz, sz), (arr.extract (j * sz) (j * sz + sz)).toList)

/-- The properties a check name stands for: a group for `rnm k`, itself otherwise. -/
def members (groups : List (List IRI)) (nameIdx : Std.HashMap IRI Nat) (u : IRI) : List IRI :=
  match nameIdx[u]? with
  | some k => if rnm k == u then (groups[k]?).getD [] else [u]
  | none => [u]

/-- Untrusted: aligned blocks covering the runs of non-candidate positions for `b`. -/
def coverFor (arr : Array IRI) (keyIdx : Std.HashMap (Nat × Nat) Nat) (nonCand : Nat → Bool) : List IRI :=
  Id.run do
    let n := arr.size
    let mut out : Array IRI := #[]
    let mut j := 0
    while j < n do
      if nonCand j then
        let mut e := j
        while e < n && nonCand e do e := e + 1
        let mut s := j
        while s < e do
          let mut sz := 1
          while s % (2 * sz) == 0 && s + 2 * sz ≤ e do sz := 2 * sz
          if sz == 1 then out := out.push arr[s]!
          else match keyIdx[(s, sz)]? with
            | some k => out := out.push (rnm k)
            | none => for t in [s:s + sz] do out := out.push arr[t]!
          s := s + sz
        j := e
      else j := j + 1
    return out.toList

/-- The check names for `b`: an untrusted `cover`, then every non-candidate property it misses. -/
def outFor (props : List IRI) (groups : List (List IRI)) (nameIdx : Std.HashMap IRI Nat)
    (cover : List IRI) (cs : Std.HashSet (IRI × IRI)) (b : IRI) : List IRI :=
  let covSet := Std.HashSet.ofList (cover.flatMap (members groups nameIdx))
  cover ++ props.filter fun r => !cs.contains (r, b) && !covSet.contains r

/-- For each individual `b`, the check names covering the properties `r` with `(r, b)` not a
    candidate: fresh super-properties of aligned blocks, then any property they miss. -/
def objOutsU (inds props : List IRI) (groupsKeyed : List ((Nat × Nat) × List IRI))
    (objCands : List (IRI × IRI)) : List (List IRI × IRI) :=
  let groups := groupsKeyed.map (·.2)
  let arr := props.toArray
  let keyIdx : Std.HashMap (Nat × Nat) Nat :=
    groupsKeyed.zipIdx.foldl (fun m p => m.insert p.1.1 p.2) {}
  let nameIdx : Std.HashMap IRI Nat := (List.range groups.length).foldl (fun m k => m.insert (rnm k) k) {}
  let cs := Std.HashSet.ofList objCands
  inds.map fun b =>
    (outFor props groups nameIdx (coverFor arr keyIdx (fun j => !cs.contains (arr[j]!, b))) cs b, b)

/-- For each data property, its well-formed candidate values. -/
def dataOuts (dataProps : List IRI) (dataCands : List (IRI × Literal)) : List (IRI × List Literal) :=
  dataProps.map fun dp =>
    (dp, (dataCands.filter fun c => c.1 == dp && (datatypeMap.lexicalValue c.2).isSome).map (·.2))

/-- Largest total size of the object completeness check (disjuncts) that is attempted. -/
def objCheckBudget : Nat := 100000

def candsGuard (cands : List (IRI × IRI)) : Bool := cands.all fun rb => !rb.1.startsWith rpre

/-- `coupledMatCore` with the completeness checks, and whether they passed. The checks run on `o`
    plus fresh super-properties of aligned blocks of the properties (`roleAxioms`), a conservative
    extension. When the object check finds an edge outside the candidates, a second run takes every
    property for the individuals it names as candidates. When the checks cannot run or be certified,
    `coupledMatCore` runs on `o` without them and the flag is `false`. -/
def coupledMatChecked (o : Ontology) (classes inds props allProps dataProps : List IRI)
    (objCands : List (IRI × IRI)) (dataCands : List (IRI × Literal)) (numWorkers : Nat := 8)
    (params : SatGraph.Coupled.CoupledParams := {}) : Option (CoupledMatOut × Bool) :=
  let gk := roleGroupsKeyed allProps
  let groups := gk.map (·.2)
  let o' := roleAxioms groups ++ o
  let run (cands : List (IRI × IRI)) :=
    if candsGuard cands then
      coupledMatCore o' classes inds props cands dataCands numWorkers params
        (objOutsU inds allProps gk cands) (dataOuts dataProps dataCands)
    else none
  -- A thunk: `let` is strict, and this classification only runs when the checks do not.
  let plain (_ : Unit) := (coupledMatCore o classes inds props objCands dataCands numWorkers params).map (·, false)
  let done (m : CoupledMatOut) : Option (CoupledMatOut × Bool) :=
    some (m, m.objOpen.isEmpty && m.dataOpen.isEmpty)
  if !(roleGuards o groups && props.all (fun r => !r.startsWith rpre)) ||
      (objOutsU inds allProps gk objCands).foldl (fun n rb => n + rb.1.length) 0 > objCheckBudget then plain ()
  else
  match run objCands with
  | none => plain ()
  | some m =>
    if m.consistent && !m.objOpen.isEmpty then
      let open_ := (m.objOpen.map (·.2)).eraseDups
      match run (objCands ++ open_.flatMap fun b => allProps.map (·, b)) with
      | some m' => done m'
      | none => plain ()
    else done m

/-- The named classes `coupledMaterializeWith` classifies. -/
def matClasses (o : Ontology) (decls : List FunctionalSyntax.EntityDecl) : List IRI :=
  (Classification.collectNamedClasses o decls).filter fun c =>
    SROIQD.isCoreClassIRI c && !usesAbsorbPrefix c && !c.startsWith pre

/-- Classes, individuals, properties, and candidates for `o`, then `coupledMatCore`. -/
def coupledMaterializeWith (o : Ontology) (decls : List FunctionalSyntax.EntityDecl := [])
    (opts : MaterializeOptions := {}) (numWorkers : Nat := 8)
    (params : SatGraph.Coupled.CoupledParams := {}) : Option (CoupledMatOut × MaterializeResult) :=
  let classes := matClasses o decls
  let inds := Classification.collectNamedIndividuals o decls
  let allProps := Materialize.collectNamedObjectProperties o decls
  let props := if opts.includeSubObjectProperties then allProps else []
  let objCands := if opts.includeObjectPropertyAssertions then objCandidates o inds allProps else []
  let dataCands := if opts.includeDataPropertyAssertions then dataCandidates o else []
  let checkProps := if opts.includeObjectPropertyAssertions then allProps else []
  let dataProps := if opts.includeDataPropertyAssertions then Materialize.namedDataProperties o decls else []
  match coupledMatChecked o classes inds props checkProps dataProps objCands dataCands numWorkers params with
  | none => none
  | some (m, complete) =>
    if m.consistent then
      let ai := assertedIndex o
      let fresh := (rawComplete m opts).filter fun ax =>
        !(ai.getD (FunctionalSyntax.renderAxiom ax) []).contains ax
      let inferred := dedupBy FunctionalSyntax.renderAxiom fresh
      some (m, { consistent := true, assertedAxioms := o, inferredAxioms := inferred,
                 materializedOntology := if opts.includeAsserted then o ++ inferred else inferred,
                 assertionsComplete := complete })
    else
      some (m, { consistent := false, assertedAxioms := o, inferredAxioms := [],
                 materializedOntology := if opts.includeAsserted then o else [] })

def coupledMaterialize (o : Ontology) (decls : List FunctionalSyntax.EntityDecl := [])
    (opts : MaterializeOptions := {}) (numWorkers : Nat := 8) : Option MaterializeResult :=
  (coupledMaterializeWith o decls opts numWorkers).map Prod.snd

section OutputProof

/-- What `coupledMatCore_sound_complete` gives about an output, for the ontology `o`. -/
def CoreOK (o : Ontology) (classes inds props : List IRI) (objCands : List (IRI × IRI))
    (dataCands : List (IRI × Literal)) (m : CoupledMatOut) : Prop :=
  (m.consistent = false → ¬ Satisfiable datatypeMap o) ∧
  (m.consistent = true →
    Satisfiable datatypeMap o ∧
    (∀ a b, (a, b) ∈ m.subsumptions ↔
      a ∈ classes ∧ b ∈ classes ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)]) ∧
    (∀ c, c ∈ m.unsatisfiable ↔
      c ∈ classes ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
    (∀ a c, (a, c) ∈ m.types ↔
      a ∈ inds ∧ c ∈ classes ∧ Entails datatypeMap o [.classAssertion (.named c) (.named a)]) ∧
    (∀ a b, (a, b) ∈ m.sameAs ↔
      a ∈ inds ∧ b ∈ inds ∧ a ≠ b ∧ Entails datatypeMap o [.sameIndividuals [.named a, .named b]]) ∧
    (∀ r s, (r, s) ∈ m.subProps ↔
      r ∈ props ∧ s ∈ props ∧ r ≠ s ∧ Entails datatypeMap o [.subObjectProperty (.named r) (.named s)]) ∧
    (∀ r a b, (r, a, b) ∈ m.objAsserts ↔
      (r, b) ∈ objCands ∧ a ∈ inds ∧ b ∈ inds ∧
      Entails datatypeMap o [.objectAssertion (.named r) (.named a) (.named b)]) ∧
    (∀ dp a l, (dp, a, l) ∈ m.dataAsserts ↔
      (dp, l) ∈ dataCands ∧ a ∈ inds ∧ Entails datatypeMap o [.dataAssertion dp (.named a) l]))

end OutputProof

end Sabrina.OWL2.CoupledMaterialize
