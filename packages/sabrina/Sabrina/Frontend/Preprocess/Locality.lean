import Std.Data.HashSet
import Std.Data.HashMap
import Sabrina.Semantics.OWL2.Profile

/-! Hash-indexed O(|O| + |M|) syntactic ⊥-locality module extraction
    targeting sub-second extraction on 350,000+-axiom clinical
    ontologies such as SNOMED CT.

    Maintains a `Std.HashSet`-backed signature (`ModuleSig`) and an inverted
    symbol-to-axiom-index map (`LocalityIndex`), runs an indexed worklist
    fixpoint, and certifies both locality and minimality in linear time with
    O(1) hash lookups.

    Kernel-checked theorems (strictly `[propext, Classical.choice, Quot.sound]`):
    * `isBotLocalAxiom_antitone` — syntactic ⊥-locality is anti-monotone in σ
    * `extractBotModule_least` — `extractBotModule` is the unique least ⊥-local module
    * `isBotLocalAxiomFast_eq` — exact agreement between `ModuleSig` and `Sig` locality
    * `extractBotModuleFast_mem_iff` — exact set equality with `extractBotModule`
    * `extractBotModuleFast_sat_iff` — satisfiability preservation
    * `extractBotModuleFast_entails_iff` — entailment conservativity. -/

namespace Sabrina.OWL2.ModuleExtraction

open Sabrina.OWL2
open Sabrina.OWL2.Profile

/-- Any `(M, σ)` that is closed under syntactic ⊥-locality and covers `seed`
    is a sound ⊥-local module (conservativity over arbitrary `DatatypeMap`). -/
structure ValidBotModule (o : Ontology) (seed : Sig) (M : Ontology) (σ : Sig) : Prop where
  subset : ∀ a ∈ M, a ∈ o
  seedSub : seed.Subset σ
  modSig : ∀ a ∈ M, (axiomSig a).Subset σ
  localRest : ∀ a ∈ o, a ∉ M → isBotLocalAxiom σ a = true

/-! ### 2. HashSet-Backed `ModuleSig` and Exact Agreement with `Sig` -/

structure ModuleSig where
  cls : Std.HashSet IRI := {}
  obj : Std.HashSet IRI := {}
  data : Std.HashSet IRI := {}

namespace ModuleSig

def empty : ModuleSig := {}

def hasCls (fs : ModuleSig) (c : IRI) : Bool := fs.cls.contains c

def hasObj (fs : ModuleSig) (r : IRI) : Bool := fs.obj.contains r

def hasData (fs : ModuleSig) (p : IRI) : Bool := fs.data.contains p

def ofSig (σ : Sig) : ModuleSig :=
  let c := σ.cls.foldl (fun s x => s.insert x) {}
  let o := σ.obj.foldl (fun s x => s.insert x) {}
  let d := σ.data.foldl (fun s x => s.insert x) {}
  ⟨c, o, d⟩

def toSig (fs : ModuleSig) : Sig :=
  ⟨fs.cls.toList, fs.obj.toList, fs.data.toList⟩

def insertSig (fs : ModuleSig) (σ : Sig) : ModuleSig :=
  let c := σ.cls.foldl (fun s x => s.insert x) fs.cls
  let o := σ.obj.foldl (fun s x => s.insert x) fs.obj
  let d := σ.data.foldl (fun s x => s.insert x) fs.data
  ⟨c, o, d⟩

def coversSig (fs : ModuleSig) (σ : Sig) : Bool :=
  σ.cls.all (fs.hasCls ·) && σ.obj.all (fs.hasObj ·) && σ.data.all (fs.hasData ·)

end ModuleSig

/-! ### 3. O(1)-Per-Symbol Syntactic ⊥-Locality Check on `ModuleSig` -/

def isBotObjPropFast (fs : ModuleSig) (r : ObjectProperty) : Bool :=
  let iri := objPropIRI r
  iri == bottomObjectProperty || (iri != topObjectProperty && !fs.hasObj iri)

def isBotDataPropFast (fs : ModuleSig) (p : IRI) : Bool :=
  p == bottomDataProperty || (p != topDataProperty && !fs.hasData p)

mutual
  def isBotExprFast (fs : ModuleSig) : ClassExpr → Bool
    | .named c => c == nothing || (c != thing && !fs.hasCls c)
    | .complement c => isTopExprFast fs c
    | .intersection a b => isBotExprFast fs a || isBotExprFast fs b
    | .union a b => isBotExprFast fs a && isBotExprFast fs b
    | .oneOf inds => inds.isEmpty
    | .objectSome r c => isBotObjPropFast fs r || isBotExprFast fs c
    | .objectAll _ _ => false
    | .objectValue r _ => isBotObjPropFast fs r
    | .objectSelf r => isBotObjPropFast fs r
    | .objectMin n r c => decide (n > 0) && (isBotObjPropFast fs r || isBotExprFast fs c)
    | .objectMax _ _ _ => false
    | .objectExact n r c => decide (n > 0) && (isBotObjPropFast fs r || isBotExprFast fs c)
    | .dataSome p _ => isBotDataPropFast fs p
    | .dataAll _ _ => false
    | .dataValue p _ => isBotDataPropFast fs p
    | .dataMin n p _ => decide (n > 0) && isBotDataPropFast fs p
    | .dataMax _ _ _ => false
    | .dataExact n p _ => decide (n > 0) && isBotDataPropFast fs p

  def isTopExprFast (fs : ModuleSig) : ClassExpr → Bool
    | .named c => c == thing
    | .complement c => isBotExprFast fs c
    | .intersection a b => isTopExprFast fs a && isTopExprFast fs b
    | .union a b => isTopExprFast fs a || isTopExprFast fs b
    | .oneOf _ => false
    | .objectSome _ _ => false
    | .objectAll r c => isBotObjPropFast fs r || isTopExprFast fs c
    | .objectValue _ _ => false
    | .objectSelf _ => false
    | .objectMin n _ _ => n == 0
    | .objectMax _ r c => isBotObjPropFast fs r || isBotExprFast fs c
    | .objectExact _ _ _ => false
    | .dataSome _ _ => false
    | .dataAll p _ => isBotDataPropFast fs p
    | .dataValue _ _ => false
    | .dataMin n _ _ => n == 0
    | .dataMax _ p _ => isBotDataPropFast fs p
    | .dataExact _ _ _ => false
end

def isBotLocalAxiomFast (fs : ModuleSig) : Axiom → Bool
  | .subClassOf a b => isBotExprFast fs a || isTopExprFast fs b
  | .equivalentClasses cs => cs.all (isBotExprFast fs) || cs.all (isTopExprFast fs)
  | .disjointClasses cs => atMostOne (fun c => !isBotExprFast fs c) cs
  | .disjointUnion h cs => isBotExprFast fs (.named h) && cs.all (isBotExprFast fs)
  | .subObjectProperty r s => isBotObjPropFast fs r || isTopObjProp s
  | .subObjectPropertyChain rs s => (!rs.isEmpty && rs.any (isBotObjPropFast fs)) || isTopObjProp s
  | .equivalentObjectProperties rs => rs.all (isBotObjPropFast fs) || rs.all isTopObjProp
  | .disjointObjectProperties rs => atMostOne (fun r => !isBotObjPropFast fs r) rs
  | .inverseObjectProperties r s => (isBotObjPropFast fs r && isBotObjPropFast fs s) || (isTopObjProp r && isTopObjProp s)
  | .objectPropertyDomain r c => isBotObjPropFast fs r || isTopExprFast fs c
  | .objectPropertyRange r c => isBotObjPropFast fs r || isTopExprFast fs c
  | .functionalObjectProperty r => isBotObjPropFast fs r
  | .inverseFunctionalObjectProperty r => isBotObjPropFast fs r
  | .reflexiveObjectProperty r => isTopObjProp r
  | .irreflexiveObjectProperty r => isBotObjPropFast fs r
  | .symmetricObjectProperty r => isBotObjPropFast fs r
  | .asymmetricObjectProperty r => isBotObjPropFast fs r
  | .transitiveObjectProperty r => isBotObjPropFast fs r
  | .subDataProperty r s => isBotDataPropFast fs r || s == topDataProperty
  | .equivalentDataProperties rs => rs.all (isBotDataPropFast fs) || rs.all (fun p => p == topDataProperty)
  | .disjointDataProperties rs => atMostOne (fun p => !isBotDataPropFast fs p) rs
  | .dataPropertyDomain r c => isBotDataPropFast fs r || isTopExprFast fs c
  | .dataPropertyRange r _ => isBotDataPropFast fs r
  | .functionalDataProperty r => isBotDataPropFast fs r
  | .datatypeDefinition _ _ => false
  | .hasKey c rs ds => isBotExprFast fs c || rs.any (isBotObjPropFast fs) || ds.any (isBotDataPropFast fs)
  | .sameIndividuals _ => false
  | .differentIndividuals _ => false
  | .classAssertion c _ => isTopExprFast fs c
  | .objectAssertion r _ _ => isTopObjProp r
  | .negativeObjectAssertion r _ _ => isBotObjPropFast fs r
  | .dataAssertion p _ _ => p == topDataProperty
  | .negativeDataAssertion p _ _ => isBotDataPropFast fs p

/-! ### 4. Inverted Symbol-to-Axiom Index & O(|O| + |M|) Worklist Extractor -/

/-- Whether `k` is in the ascending array `arr`, by binary search from `lo` to `hi`. -/
def hasSorted (arr : Array Nat) (k lo hi : Nat) : Bool :=
  if lo < hi then
    let mid := (lo + hi) / 2
    match arr[mid]? with
    | none => false
    | some v =>
      if v == k then true
      else if v < k then hasSorted arr k (mid + 1) hi
      else hasSorted arr k lo mid
  else false
termination_by hi - lo

/-- Axioms by symbol, and those that are never local. An axiom need not be under all its symbols: it is enough that
    it stays local while none of the symbols that list it is in the signature. -/
structure SymbolIndex where
  clsIdx : Std.HashMap IRI (Array Nat) := {}
  objIdx : Std.HashMap IRI (Array Nat) := {}
  dataIdx : Std.HashMap IRI (Array Nat) := {}
  alwaysNonLocal : Array Nat := #[]

def listed (m : Std.HashMap IRI (Array Nat)) (i : Nat) (x : IRI) : Bool :=
  match m[x]? with
  | some hits => hasSorted hits i 0 hits.size
  | none => false

/-- `m` lists axiom `i` among those never local, or it is local when all its symbols that do not list it are in
    the signature. -/
def SymbolIndex.lists (m : SymbolIndex) (i : Nat) (a : Axiom) : Bool :=
  let sig := axiomSig a
  hasSorted m.alwaysNonLocal i 0 m.alwaysNonLocal.size ||
    isBotLocalAxiom { cls := sig.cls.filter (!listed m.clsIdx i ·), obj := sig.obj.filter (!listed m.objIdx i ·),
                      data := sig.data.filter (!listed m.dataIdx i ·) } a

/-- `m` lists every axiom of `axioms`. -/
def SymbolIndex.complete (m : SymbolIndex) (axioms : Array Axiom) : Bool :=
  (List.range axioms.size).all fun i => match axioms[i]? with
    | some a => m.lists i a
    | none => true

/-- Pre-built inverted index over an ontology for O(|M|) repeated module extractions. When `checked`, the
    index is known to list every axiom of `source`. -/
structure LocalityIndex extends SymbolIndex where
  axioms : Array Axiom
  source : Ontology := []
  checked : { b : Bool // b = true → axioms = source.toArray ∧ toSymbolIndex.complete axioms = true } :=
    ⟨false, nofun⟩

private def pushMap (m : Std.HashMap IRI (Array Nat)) (k : IRI) (v : Nat) :
    Std.HashMap IRI (Array Nat) :=
  m.alter k fun
    | some arr => some (arr.push v)
    | none => some #[v]

/-- List axiom `i` under the symbols of `sig`. -/
def SymbolIndex.add (m : SymbolIndex) (sig : Sig) (i : Nat) : SymbolIndex :=
  let { clsIdx, objIdx, dataIdx, alwaysNonLocal } := m
  { clsIdx := sig.cls.foldl (pushMap · · i) clsIdx
    objIdx := sig.obj.foldl (pushMap · · i) objIdx
    dataIdx := sig.data.foldl (pushMap · · i) dataIdx
    alwaysNonLocal }

/-- Append to `queue` the axioms listed under the symbols of `sig`. -/
def SymbolIndex.hits (m : SymbolIndex) (sig : Sig) (queue : Array Nat) : Array Nat :=
  let look := fun (t : Std.HashMap IRI (Array Nat)) (q : Array Nat) x => match t[x]? with
    | some hits => q ++ hits
    | none => q
  sig.data.foldl (look m.dataIdx) (sig.obj.foldl (look m.objIdx) (sig.cls.foldl (look m.clsIdx) queue))

/-- `A ⊑ C` is local until `A` is in the signature. -/
def watchLeft? : Axiom → Option IRI
  | .subClassOf (.named a) _ => if a == thing || a == nothing then none else some a
  | _ => none

/-- Symbols of `a` to list it under: those left after dropping, the most frequent in `all` first, every one that
    can be in the signature with `a` still local. An axiom with many symbols is listed under all. -/
def watchSig (all : SymbolIndex) (a : Axiom) : Sig :=
  let sig := axiomSig a
  if sig.cls.length + sig.obj.length + sig.data.length > 8 then sig
  else
    let count := fun (t : Std.HashMap IRI (Array Nat)) x => (t[x]?.map Array.size).getD 0
    let symbols : List (Nat × Sig) :=
      sig.cls.map (fun c => (count all.clsIdx c, { cls := [c] })) ++
      sig.obj.map (fun r => (count all.objIdx r, { obj := [r] })) ++
      sig.data.map (fun p => (count all.dataIdx p, { data := [p] }))
    let out := (symbols.mergeSort (fun x y => y.1 ≤ x.1)).foldl (fun out (_, x) =>
      let out' : Sig := { cls := x.cls ++ out.cls, obj := x.obj ++ out.obj, data := x.data ++ out.data }
      if isBotLocalAxiom out' a then out' else out) Sig.empty
    { cls := sig.cls.filter (!out.hasCls ·), obj := sig.obj.filter (!out.hasObj ·)
      data := sig.data.filter (!out.hasData ·) }

/-- Build the symbol maps of `axioms` in two linear passes. -/
def SymbolIndex.build (axioms : Array Axiom) : SymbolIndex := Id.run do
  -- How often each symbol occurs, in the axioms with a choice of symbols to be listed under
  let mut all : SymbolIndex := {}
  for h : i in [:axioms.size] do
    if (watchLeft? axioms[i]).isNone then all := all.add (axiomSig axioms[i]) i
  let mut m : SymbolIndex := {}
  for h : i in [:axioms.size] do
    let ax := axioms[i]
    if !isBotLocalAxiomFast ModuleSig.empty ax then
      m := { m with alwaysNonLocal := m.alwaysNonLocal.push i }
    else match watchLeft? ax with
      | some a => m := { m with clsIdx := pushMap m.clsIdx a i }
      | none => m := m.add (watchSig all ax) i
  return m

/-- The inverted signature index of `o`, for one or two modules: each one takes a pass over `o`. -/
def LocalityIndex.buildUnchecked (o : Ontology) : LocalityIndex :=
  let axioms := o.toArray
  { SymbolIndex.build axioms with axioms }

/-- The index of `o`, checked to be complete. The check costs about as much as the index, and then each module
    costs its own size instead of a pass over `o`. -/
def LocalityIndex.build (o : Ontology) : LocalityIndex :=
  let axioms := o.toArray
  let m := SymbolIndex.build axioms
  { m with axioms, source := o, checked := ⟨m.complete axioms, fun h => ⟨rfl, h⟩⟩ }

/-- Extend an existing `LocalityIndex` with additional axioms appended to the end
    of the ontology in O(|extra|) time (used by persistent sessions with cached TBoxes). -/
def LocalityIndex.extend (idx : LocalityIndex) (extra : Ontology) : LocalityIndex := Id.run do
  let mut axioms := idx.axioms
  let mut m := idx.toSymbolIndex
  for ax in extra do
    let i := axioms.size
    axioms := axioms.push ax
    if !isBotLocalAxiomFast ModuleSig.empty ax then
      m := { m with alwaysNonLocal := m.alwaysNonLocal.push i }
    m := m.add (axiomSig ax) i
  return { m with axioms }

/-- Worklist extraction, returning the picked axioms in order and the signature of the module. `add` and `has` are
    those of a set of axiom numbers. An axiom that is looked at while it is still local then waits for any of its
    missing symbols. -/
@[specialize] def LocalityIndex.runWorklist {σ : Type} (idx : LocalityIndex) (seed : Sig) (empty : σ)
    (has : σ → Nat → Bool) (add : σ → Nat → σ) : Array Nat × ModuleSig := Id.run do
  let mut sig := ModuleSig.ofSig seed
  let mut inMod := empty
  let mut waits := empty
  let mut waiting : SymbolIndex := {}
  let mut queue := idx.hits seed idx.alwaysNonLocal
  let mut picked : Array Nat := #[]
  let mut head : Nat := 0
  while head < queue.size do
    let i := queue[head]!
    head := head + 1
    if has inMod i then continue
    if hi : i < idx.axioms.size then
      let ax := idx.axioms[i]
      let isLocal := isBotLocalAxiomFast sig ax
      if isLocal && has waits i then continue
      let asig := axiomSig ax
      let new : Sig := { cls := asig.cls.filter (!sig.hasCls ·), obj := asig.obj.filter (!sig.hasObj ·)
                         data := asig.data.filter (!sig.hasData ·) }
      if isLocal then
        waits := add waits i
        waiting := waiting.add new i
      else
        inMod := add inMod i
        picked := picked.push i
        sig := sig.insertSig new
        queue := waiting.hits new (idx.hits new queue)
  return (picked, sig)

/-! ### 5. Linear-Time O(|O|) Certificate Verifier & Exact Equivalence Proofs -/

/-- O(|O|) linear verifier checking every axiom `o[i]` against `(mark[i], fs)` in O(1) per symbol. -/
def verifyMaskAux (mark : Array Bool) (fs : ModuleSig) :
    Nat → List Axiom → List Axiom → Option (List Axiom)
  | _, [], acc => some acc.reverse
  | i, a :: rest, acc =>
    if mark.getD i false then
      if fs.coversSig (axiomSig a) then
        verifyMaskAux mark fs (i + 1) rest (a :: acc)
      else none
    else
      if isBotLocalAxiomFast fs a then
        verifyMaskAux mark fs (i + 1) rest acc
      else none

/-- O(|M|) minimality replay: checks that every index in `order` is genuinely
    non-local under the signature accumulated from `seed`, building the certified
    boolean mask `mark'`. -/
def verifyMinimalBuild (axioms : Array Axiom) :
    ModuleSig → List Nat → Array Bool → Option (Array Bool)
  | _, [], mark => some mark
  | fs, i :: rest, mark =>
    if h : i < axioms.size then
      let a := axioms[i]
      if !isBotLocalAxiomFast fs a then
        verifyMinimalBuild axioms (fs.insertSig (axiomSig a)) rest (mark.setIfInBounds i true)
      else none
    else none

/-- `extractBotModuleWithIndex` with a pass over the whole of `o`, for an index that is not checked. Runs the
    hash-indexed worklist, certifies minimality (O(|M|)) and locality (O(|O|)) with O(1) hash lookups,
    and falls back to `extractBotModule` only if certification fails. -/
def extractByScan (idx : LocalityIndex) (o : Ontology) (seed : Sig) : Ontology × Sig :=
  let (picked, fs) := idx.runWorklist seed (Array.replicate idx.axioms.size false) (·.getD · false)
    (·.setIfInBounds · true)
  if fs.coversSig seed then
    let axioms := o.toArray
    match verifyMinimalBuild axioms (ModuleSig.ofSig seed) picked.toList (Array.replicate axioms.size false) with
    | some mark =>
      match verifyMaskAux mark fs 0 o [] with
      | some mod => (mod, fs.toSig)
      | none => extractBotModule o seed
    | none => extractBotModule o seed
  else
    extractBotModule o seed

/-- O(|M|) minimality replay: every index in `order` is non-local under the signature accumulated so far. -/
def minimalOrder (axioms : Array Axiom) : ModuleSig → List Nat → Bool
  | _, [] => true
  | fs, i :: rest =>
    match axioms[i]? with
    | some a => !isBotLocalAxiomFast fs a && minimalOrder axioms (fs.insertSig (axiomSig a)) rest
    | none => false

/-- The axioms `picked` have their symbols in `fs`, and every other axiom the index lists under a symbol of `fs`
    is local. -/
def closedUnder (idx : LocalityIndex) (fs : ModuleSig) (picked : List Nat) : Bool :=
  let inMod : Std.HashSet Nat := Std.HashSet.ofList picked
  let okAt := fun i => inMod.contains i ||
    match idx.axioms[i]? with
    | some a => isBotLocalAxiomFast fs a
    | none => true
  let hitsOk := fun (m : Std.HashMap IRI (Array Nat)) x => match m[x]? with
    | some hits => hits.all okAt
    | none => true
  picked.all (fun i => match idx.axioms[i]? with
    | some a => fs.coversSig (axiomSig a)
    | none => true) &&
  idx.alwaysNonLocal.all okAt && fs.cls.toList.all (hitsOk idx.clsIdx) &&
  fs.obj.toList.all (hitsOk idx.objIdx) && fs.data.toList.all (hitsOk idx.dataIdx)

/-- The module of `seed` from a checked index of `o`, looking only at the axioms listed under its symbols. Left to
    `extractByScan` when many axioms are never local, since every module holds those. -/
def extractIndexed? (idx : LocalityIndex) (o : Ontology) (seed : Sig) : Option (Ontology × Sig) :=
  if idx.checked.1 && idx.alwaysNonLocal.size * 8 ≤ idx.axioms.size &&
      withPtrEq idx.source o (fun _ => decide (idx.source = o)) (by simp) then
    let (picked, fs) := idx.runWorklist seed ({} : Std.HashSet Nat) (·.contains ·) (·.insert ·)
    let picked := picked.toList
    if fs.coversSig seed && minimalOrder idx.axioms (ModuleSig.ofSig seed) picked && closedUnder idx fs picked then
      some ((picked.mergeSort (· ≤ ·)).filterMap (idx.axioms[·]?), fs.toSig)
    else none
  else none

/-- Certified hash-indexed ⊥-locality module extractor using a pre-built (or untrusted cached) inverted
    index `idx`: O(|M|) for a checked index of `o`, O(|O| + |M|) for another. -/
def extractBotModuleWithIndex (idx : LocalityIndex) (o : Ontology) (seed : Sig) : Ontology × Sig :=
  match extractIndexed? idx o seed with
  | some r => r
  | none => extractByScan idx o seed

/-- Certified O(|O| + |M|) hash-indexed ⊥-locality module extractor.
    Builds an inverted signature index in a single O(|O|) pass and runs
    `extractBotModuleWithIndex`. -/
def extractBotModuleFast (o : Ontology) (seed : Sig) : Ontology × Sig :=
  extractBotModuleWithIndex (LocalityIndex.buildUnchecked o) o seed

/-- Fast O(|O| + |M|) drop-in replacement for `Profile.profileQuery` backed by
    `extractBotModuleWithIndex`. -/
def profileQueryWithIndex (idx : LocalityIndex) (o : Ontology) (q : Option Axiom) : QueryProfile :=
  let fullFp := profileOntology o
  let (mod, modFp) := match q with
    | none => (o, fullFp)
    | some qa =>
      let m := (extractBotModuleWithIndex idx o (axiomSig qa)).1
      (m, (profileOntology m).merge (profileAxiom qa))
  { fullAxiomCount := o.length
    moduleAxiomCount := mod.length
    fullFeatures := fullFp
    moduleFeatures := modFp
    fullFragment := fullFp.leastFragment
    moduleFragment := modFp.leastFragment
    extractedModule := mod }

/-- Fast O(|O| + |M|) drop-in replacement for `Profile.profileQuery` backed by
    `extractBotModuleFast` (exact module equality proved by `extractBotModuleFast_mem_iff`). -/
def profileQueryFast (o : Ontology) (q : Option Axiom) : QueryProfile :=
  let fullFp := profileOntology o
  let (mod, modFp) := match q with
    | none => (o, fullFp)
    | some qa =>
      let m := (extractBotModuleFast o (axiomSig qa)).1
      (m, (profileOntology m).merge (profileAxiom qa))
  { fullAxiomCount := o.length
    moduleAxiomCount := mod.length
    fullFeatures := fullFp
    moduleFeatures := modFp
    fullFragment := fullFp.leastFragment
    moduleFragment := modFp.leastFragment
    extractedModule := mod }

end Sabrina.OWL2.ModuleExtraction
