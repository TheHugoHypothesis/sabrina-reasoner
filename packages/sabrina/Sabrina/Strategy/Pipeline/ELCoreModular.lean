import Sabrina.Strategy.Pipeline.EL
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Calculi.Saturation.ParallelEL
import Sabrina.Frontend.Preprocess.Locality
import Sabrina.Semantics.OWL2.RealHierarchy
import Sabrina.Observability.Trace

/-!
# Certified EL-Core ⊥-Locality Modular Classification

When a large ontology `o` is mostly $\mathcal{EL}^{++}$ (`oEL`, e.g. 80k–200k classes) with a
relatively small set of non-EL axioms (`oNonEL`, e.g. 26 `ObjectUnionOf` axioms in `ore_ont_4208`),
global saturation on `o` blows up memory and time across all 80k classes even though >99% of
classes never interact with `oNonEL`.

This module implements the **EL-Core ⊥-Locality Sandwich**:
1. Partition `o` into `oEL` (axioms accepted by `EL.normAxiom`) and `oNonEL`.
2. Classify `oEL` in parallel with `ParallelEL.classifyParallelELCore` (~1–2 s).
   - If `oEL` is inconsistent, `o` is immediately inconsistent (`oEL ⊆ o`).
3. Heuristically compute `safeCls ⊆ namedClasses` that do not reach `oNonEL`, extract the
   certified ⊥-module `(mSafe, σSafe) := extractBotModuleWithIndex idxEL oEL safeCls`, and
   **certify** `oNonEL.all (isBotLocalAxiomFast (ModuleSig.ofSig σSafe)) = true`.
   - When certified, `mSafe` is a `ValidBotModule` of the **entire** ontology `o` with
     `mSafe ⊆ oEL`, so every `a ∈ σSafe.classes` has the **exact same** unsatisfiability and
     superclasses in `o` as in `oEL`!
4. For the remaining classes `resCls := namedClasses \ σSafe.classes`, extract the certified
   ⊥-module `(mRes, σRes) := extractBotModuleFast o resCls` (typically <1–5% of `o`), classify
   `mRes` with the exact full classifier (`classifyRes`), and merge the two exact hierarchies
   into a `CompactELHierarchy` without materializing flat `List (IRI × IRI)` pairs for the EL core.
-/

namespace Sabrina.OWL2.ELCoreModular

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.EL
open Sabrina.OWL2.Classification
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction

/-- Whether `ax` is accepted by EL++ normalization (`normAxiom`). -/
def isELAxiomCandidate (ax : Axiom) : Bool :=
  (normAxiom ax {}).isSome

/-! ### Positive-Monotone Object-Property Erasure

If an object property `r ∈ S` (where `r ≠ bottomObjectProperty`) appears only in positive
(monotone) positions throughout `oKeep` (e.g. `SubClassOf(A, ∃r.B)` on the RHS, never on the LHS
or under negation/universals/cardinality/domain/range), then replacing every `r ∈ S` by the
universal relation `fun _ _ => True` preserves every model of `oKeep` and trivially satisfies
`SymmetricObjectProperty(r)`, `InverseObjectProperties(r, s)`, `TransitiveObjectProperty(r)`, and
`ReflexiveObjectProperty(r)`. Since class interpretations are untouched, consistency and all
named class subsumptions are preserved identically over any `DatatypeMap`. -/

def inUnivObj (S : Std.HashSet IRI) (r : IRI) : Bool :=
  r != bottomObjectProperty && S.contains r

def propInUnivObj (S : Std.HashSet IRI) : ObjectProperty → Bool
  | .named r => inUnivObj S r
  | .inverse r => inUnivObj S r

def withUnivObjProps {dm : DatatypeMap} (S : Std.HashSet IRI) (i : Interpretation dm) :
    Interpretation dm where
  Object := i.Object
  objectNonempty := i.objectNonempty
  Data := i.Data
  dataNonempty := i.dataNonempty
  embedValue := i.embedValue
  embedValue_injective := i.embedValue_injective
  classes := i.classes
  objectProperties := fun r x y => if inUnivObj S r = true then True else i.objectProperties r x y
  dataProperties := i.dataProperties
  individuals := i.individuals
  datatypes := i.datatypes
  literalValue := i.literalValue
  lexicalAgreement := i.lexicalAgreement
  named := i.named
  namedIndividual := i.namedIndividual
  thingExt := i.thingExt
  nothingExt := i.nothingExt
  topObjectExt := fun x y => by
    by_cases h : inUnivObj S topObjectProperty = true
    · simp [h]
    · simp [h]; exact i.topObjectExt x y
  bottomObjectExt := fun x y => by
    have h : inUnivObj S bottomObjectProperty = false := by simp [inUnivObj]
    simp [h]; exact i.bottomObjectExt x y
  topDataExt := i.topDataExt
  bottomDataExt := i.bottomDataExt
  literalDatatypeExt := i.literalDatatypeExt
  datatypeAgreement := i.datatypeAgreement

def noObjPropInExpr (S : Std.HashSet IRI) : ClassExpr → Bool
  | .named _ => true
  | .complement c => noObjPropInExpr S c
  | .intersection a b => noObjPropInExpr S a && noObjPropInExpr S b
  | .union a b => noObjPropInExpr S a && noObjPropInExpr S b
  | .oneOf _ => true
  | .objectSome r c => !propInUnivObj S r && noObjPropInExpr S c
  | .objectAll r c => !propInUnivObj S r && noObjPropInExpr S c
  | .objectValue r _ => !propInUnivObj S r
  | .objectSelf r => !propInUnivObj S r
  | .objectMin _ r c => !propInUnivObj S r && noObjPropInExpr S c
  | .objectMax _ r c => !propInUnivObj S r && noObjPropInExpr S c
  | .objectExact _ r c => !propInUnivObj S r && noObjPropInExpr S c
  | .dataSome _ _ => true
  | .dataAll _ _ => true
  | .dataValue _ _ => true
  | .dataMin _ _ _ => true
  | .dataMax _ _ _ => true
  | .dataExact _ _ _ => true

def posObjPropInExpr (S : Std.HashSet IRI) : ClassExpr → Bool
  | .named _ => true
  | .intersection a b => posObjPropInExpr S a && posObjPropInExpr S b
  | .union a b => posObjPropInExpr S a && posObjPropInExpr S b
  | .oneOf _ => true
  | .objectSome _ c => posObjPropInExpr S c
  | .objectValue _ _ => true
  | .objectSelf _ => true
  | .dataSome _ _ => true
  | .dataAll _ _ => true
  | .dataValue _ _ => true
  | .dataMin _ _ _ => true
  | .dataMax _ _ _ => true
  | .dataExact _ _ _ => true
  | c => noObjPropInExpr S c

def objPropMonotoneAxiom (S : Std.HashSet IRI) : Axiom → Bool
  | .subClassOf a b => noObjPropInExpr S a && posObjPropInExpr S b
  | .equivalentClasses cs => cs.all (noObjPropInExpr S)
  | .disjointClasses cs => cs.all (noObjPropInExpr S)
  | .disjointUnion _ cs => cs.all (noObjPropInExpr S)
  | .subObjectProperty r s => propInUnivObj S s || (!propInUnivObj S r && !propInUnivObj S s)
  | .subObjectPropertyChain rs s => propInUnivObj S s || (rs.all (!propInUnivObj S ·) && !propInUnivObj S s)
  | .equivalentObjectProperties rs => rs.all (propInUnivObj S) || rs.all (!propInUnivObj S ·)
  | .disjointObjectProperties rs => rs.all (!propInUnivObj S ·)
  | .inverseObjectProperties r s =>
    (propInUnivObj S r && propInUnivObj S s) || (!propInUnivObj S r && !propInUnivObj S s)
  | .objectPropertyDomain r c => !propInUnivObj S r && noObjPropInExpr S c
  | .objectPropertyRange r c => !propInUnivObj S r && noObjPropInExpr S c
  | .functionalObjectProperty r => !propInUnivObj S r
  | .inverseFunctionalObjectProperty r => !propInUnivObj S r
  | .reflexiveObjectProperty _ => true
  | .irreflexiveObjectProperty r => !propInUnivObj S r
  | .symmetricObjectProperty _ => true
  | .asymmetricObjectProperty r => !propInUnivObj S r
  | .transitiveObjectProperty _ => true
  | .subDataProperty _ _ => true
  | .equivalentDataProperties _ => true
  | .disjointDataProperties _ => true
  | .dataPropertyDomain _ c => noObjPropInExpr S c
  | .dataPropertyRange _ _ => true
  | .functionalDataProperty _ => true
  | .datatypeDefinition _ _ => true
  | .hasKey c rs _ => noObjPropInExpr S c && rs.all (!propInUnivObj S ·)
  | .sameIndividuals _ => true
  | .differentIndividuals _ => true
  | .classAssertion c _ => posObjPropInExpr S c
  | .objectAssertion _ _ _ => true
  | .negativeObjectAssertion r _ _ => !propInUnivObj S r
  | .dataAssertion _ _ _ => true
  | .negativeDataAssertion _ _ _ => true

def isUnivSatisfiedAxiom (S : Std.HashSet IRI) : Axiom → Bool
  | .symmetricObjectProperty r => propInUnivObj S r
  | .transitiveObjectProperty r => propInUnivObj S r
  | .reflexiveObjectProperty r => propInUnivObj S r
  | .inverseObjectProperties r s => propInUnivObj S r && propInUnivObj S s
  | _ => false

/-- Untrusted heuristic to find object properties `S` that can be safely erased from `oNonEL`
    via `univObjProp_erasure_exact` (empty when there are none). -/
def erasableObjProps (oEL oNonEL : Ontology) : Std.HashSet IRI := Id.run do
  let mut cand : Std.HashSet IRI := {}
  for ax in oNonEL do
    match ax with
    | .symmetricObjectProperty (.named r) | .symmetricObjectProperty (.inverse r)
    | .transitiveObjectProperty (.named r) | .transitiveObjectProperty (.inverse r)
    | .reflexiveObjectProperty (.named r) | .reflexiveObjectProperty (.inverse r) =>
      if r != bottomObjectProperty then cand := cand.insert r
    | .inverseObjectProperties p q =>
      let rp := match p with | .named r | .inverse r => r
      let rq := match q with | .named r | .inverse r => r
      if rp != bottomObjectProperty && rq != bottomObjectProperty then
        cand := (cand.insert rp).insert rq
    | _ => pure ()
  if cand.isEmpty then return {}
  -- Close cand upward under SubObjectPropertyOf(p, q) and EquivalentObjectProperties
  let mut changed := true
  while changed do
    changed := false
    for ax in oEL do
      match ax with
      | .subObjectProperty p q =>
        let rp := match p with | .named r | .inverse r => r
        let rq := match q with | .named r | .inverse r => r
        if cand.contains rp && !cand.contains rq && rq != bottomObjectProperty then
          cand := cand.insert rq; changed := true
      | _ => pure ()
    for ax in oNonEL do
      match ax with
      | .inverseObjectProperties p q =>
        let rp := match p with | .named r | .inverse r => r
        let rq := match q with | .named r | .inverse r => r
        if cand.contains rp && !cand.contains rq && rq != bottomObjectProperty then
          cand := cand.insert rq; changed := true
        if cand.contains rq && !cand.contains rp && rp != bottomObjectProperty then
          cand := cand.insert rp; changed := true
      | _ => pure ()
  -- Iteratively remove any property from cand that violates objPropMonotoneAxiom on oEL or kept oNonEL
  let mut S := cand
  for _ in [0:4] do
    let mut bad : Std.HashSet IRI := {}
    let markProp (p : ObjectProperty) (b : Std.HashSet IRI) : Std.HashSet IRI :=
      let r := match p with | .named x | .inverse x => x
      if S.contains r then b.insert r else b
    let markSigObj (ax : Axiom) (b : Std.HashSet IRI) : Std.HashSet IRI :=
      (axiomSig ax).obj.foldl (fun acc r => if S.contains r then acc.insert r else acc) b
    for ax in oEL do
      if !objPropMonotoneAxiom S ax then
        match ax with
        | .subObjectProperty p _ => bad := markProp p bad
        | .subObjectPropertyChain ps _ => bad := ps.foldl (fun acc p => markProp p acc) bad
        | _ => bad := markSigObj ax bad
    for ax in oNonEL do
      if !isUnivSatisfiedAxiom S ax && !objPropMonotoneAxiom S ax then
        bad := markSigObj ax bad
    if bad.isEmpty then break
    let mut nextS : Std.HashSet IRI := {}
    for r in S do
      if !bad.contains r then nextS := nextS.insert r
    S := nextS
    if S.isEmpty then return {}
  return S

/-- Drop the non-EL axioms that hold once the erasable properties are universal, if every kept
    axiom is certified monotone in them. -/
def erasePositiveObjProps (oEL oNonEL : Ontology) : Ontology :=
  let S := erasableObjProps oEL oNonEL
  if S.isEmpty then oNonEL
  else
    let kept := oNonEL.filter (!isUnivSatisfiedAxiom S ·)
    if oEL.all (objPropMonotoneAxiom S) && kept.all (objPropMonotoneAxiom S) then kept else oNonEL

/-- Untrusted fast heuristic: compute the set of classes that may reach any non-EL axiom
    upward through class inclusions / equivalences / disjointness in `oEL`.
    Soundness does NOT depend on this heuristic: it is certified afterwards by
    `oNonEL.all (isBotLocalAxiomFast fsSafe)`. -/
def computeBadClasses (oEL oNonEL : Ontology) : Std.HashSet IRI := Id.run do
  let mut bad : Std.HashSet IRI := {}
  for ax in oNonEL do
    for c in (axiomSig ax).cls do
      bad := bad.insert c
  -- Count class frequencies in oEL so we can block complex defining expressions
  -- via their single lowest-frequency class (which suffices to make an intersection/existential ⊥).
  let mut freq : Std.HashMap IRI Nat := {}
  for ax in oEL do
    for c in (axiomSig ax).cls do
      freq := freq.alter c fun o => some (o.getD 0 + 1)
  let pickMinFreq (cs : List IRI) (avoid : IRI) : Option IRI :=
    cs.foldl (init := none) fun best c =>
      if c == avoid then best
      else match best with
        | none => some c
        | some b => if freq.getD c 0 < freq.getD b 0 then some c else some b
  let mut rev : Std.HashMap IRI (Array IRI) := {}
  let addEdge (r l : IRI) (mp : Std.HashMap IRI (Array IRI)) : Std.HashMap IRI (Array IRI) :=
    mp.alter r fun o => some ((o.getD #[]).push l)
  for ax in oEL do
    match ax with
    | .subClassOf lhs rhs =>
      let lCls := (exprSig lhs).cls
      let rCls := (exprSig rhs).cls
      match lhs with
      | .named a =>
        for r in rCls do
          if a != r then rev := addEdge r a rev
      | _ =>
        -- Complex LHS (e.g. A ⊓ ∃r.B ⊑ C): blocking its lowest-frequency class makes LHS = ⊥.
        for r in rCls do
          if let some m := pickMinFreq lCls r then
            rev := addEdge r m rev
    | .equivalentClasses cs =>
      -- Propagate into defined named classes from their defining expressions,
      -- AND from a bad defined class to the lowest-frequency class in each defining expression
      -- so `extractBotModule` cannot pull the equivalence back in from the RHS.
      let named := cs.filterMap fun | .named c => some c | _ => none
      let complex := cs.filter fun | .named _ => false | _ => true
      let allC := cs.flatMap fun c => (exprSig c).cls
      for r in allC do
        for l in named do
          if l != r then rev := addEdge r l rev
      for l in named do
        for e in complex do
          if let some m := pickMinFreq (exprSig e).cls l then
            rev := addEdge l m rev
    | .disjointClasses cs =>
      let allC := cs.flatMap fun c => (exprSig c).cls
      for r in allC do
        for l in allC do
          if l != r then rev := addEdge r l rev
    | _ => pure ()
  let mut q : Array IRI := bad.toArray
  let mut qi : Nat := 0
  while qi < q.size do
    let u := q[qi]!
    qi := qi + 1
    for v in rev.getD u #[] do
      if !bad.contains v then
        bad := bad.insert v
        q := q.push v
  return bad

/-! ### The residual side of the merge -/

/-- Class name -> index in `NC`. -/
def nameIndex (NC : List IRI) : Std.HashMap IRI Nat :=
  NC.zipIdx.foldl (fun m (c, i) => m.insert c i) {}

/-- For each class, the indices of its superclasses in a list of subsumption pairs. -/
def supIndex (idx : Std.HashMap IRI Nat) (subs : List (IRI × IRI)) :
    Std.HashMap IRI (Std.HashSet Nat) :=
  subs.foldl (fun m (a, b) =>
    match idx[b]? with
    | some j => m.alter a fun cur => some ((cur.getD {}).insert j)
    | none => m) {}

/-- Merge the EL core (for the `safe` classes) with the exact hierarchy of the residual module
    (for the others). -/
def mergeResidual (cert : ParallelEL.ELCertState) (core : ParallelEL.CompactELHierarchy)
    (res : ClassHierarchy) (safe : Std.HashSet IRI) (NC : List IRI) (numWorkers : Nat) :
    ParallelEL.CompactELHierarchy :=
  let names := NC.toArray
  let ids := core.classIds
  let sup := supIndex (nameIndex NC) res.subsumptions
  let bot : Std.HashSet IRI := res.unsatisfiable.foldl (fun s c => s.insert c) {}
  let isSafe : Array Bool := names.map safe.contains
  ParallelEL.taxonomyOf names ids
    (fun i => if isSafe.getD i false then cert.hasSub (ids.getD i 0) 1
      else bot.contains (names.getD i thing))
    (fun i => if isSafe.getD i false then core.superClasses.getD i #[]
      else (sup[names.getD i thing]?.getD {}).toList.toArray)
    (fun i j => if isSafe.getD i false then cert.hasSub (ids.getD i 0) (ids.getD j 0)
      else (sup[names.getD i thing]?.getD {}).contains j) numWorkers

/-- The ⊥-module of `oEL` for `cls`, by its signature, with the axioms of `oNonEL` that are not
    ⊥-local for it. With none left it is a module of `oEL ++ oNonEL`. -/
def localModule (idx : LocalityIndex) (oEL oNonEL : Ontology) (cls : List IRI) :
    ModuleSig × Ontology :=
  let fs := ModuleSig.ofSig (extractBotModuleWithIndex idx oEL { cls := cls, obj := [], data := [] }).2
  (fs, oNonEL.filter (!isBotLocalAxiomFast fs ·))

/-- A module that is local for `oNonEL`, if the heuristic finds one covering half of the classes:
    first the classes that cannot reach `oNonEL`, then one retry without those of the violations. -/
def findLocalModule (oEL oNonEL : Ontology) (namedClasses : List IRI) : Option ModuleSig :=
  -- Run the cheap ⊥-locality split check BEFORE ParallelEL so non-splittable ontologies abort fast.
  let badCls := Observability.timed "el_mod.bad_cls"
    (fun _ => computeBadClasses oEL oNonEL)
    (fun s => [("bad", .nat s.size)])
  let safeCls := namedClasses.filter (!badCls.contains ·)
  if safeCls.length * 2 < namedClasses.length then none
  else
    let idxEL := Observability.timed "el_mod.idx_el" (fun _ => LocalityIndex.buildUnchecked oEL) (fun _ => [])
    let first := Observability.timed "el_mod.mod_safe"
      (fun _ => localModule idxEL oEL oNonEL safeCls)
      (fun r => [("mod_cls", .nat r.1.cls.size), ("viol", .nat r.2.length)])
    if first.2.isEmpty then some first.1
    else if first.2.length > 16 then none
    else
      let extraBad := first.2.foldl (init := badCls) fun acc ax =>
        (axiomSig ax).cls.foldl (fun s c => s.insert c) acc
      let safeCls1 := namedClasses.filter (!extraBad.contains ·)
      if safeCls1.length * 2 < namedClasses.length then none
      else
        let second := localModule idxEL oEL oNonEL safeCls1
        if second.2.isEmpty then some second.1 else none

/-- Certified EL-Core ⊥-Locality Modular classifier returning `CompactELHierarchy`.
    `classifyRes` is any certified exact classifier (e.g. `classifyOntologyFastWithModelRuntime`). -/
def classifyELCoreModularCompact (o : Ontology) (namedClasses : List IRI)
    (numWorkers : Nat := 8)
    (classifyRes : Ontology → List IRI → Option ClassHierarchy) :
    Option ParallelEL.CompactELHierarchy :=
  if namedClasses.length < 25000 || o.length < 50000 then none
  else
    let (oEL, oNonEL0) := o.partition isELAxiomCandidate
    if oEL.length < 40000 || oNonEL0.isEmpty || oNonEL0.length * 4 > oEL.length then none
    else splitClassify oEL oNonEL0 namedClasses numWorkers classifyRes
where
  /-- The classifier on a given split, without the size limits that decide when it pays off. -/
  splitClassify (oEL oNonEL0 : Ontology) (namedClasses : List IRI) (numWorkers : Nat)
      (classifyRes : Ontology → List IRI → Option ClassHierarchy) :
      Option ParallelEL.CompactELHierarchy :=
    let oNonEL := Observability.timed "el_mod.erase_obj"
      (fun _ => erasePositiveObjProps oEL oNonEL0)
      (fun r => [("before", .nat oNonEL0.length), ("after", .nat r.length)])
    let core := fun (_ : Unit) =>
      match Observability.timed "el_mod.normalize_el"
          (fun _ => normalizeEL oEL namedClasses)
          (fun r => [("axioms", .nat (match r with | some xs => xs.length | none => 0))]) with
      | none => none
      | some elAxs => Observability.timed "el_mod.parallel_el"
          (fun _ => ParallelEL.classifyParallelELCore elAxs namedClasses numWorkers)
          (fun r => [("answered", .bool r.isSome)])
    -- All non-EL axioms were certified positive-monotone erasable: pure ParallelEL on oEL is exact!
    if oNonEL.isEmpty then (core ()).map fun (_, _, h) => h
    else
      match findLocalModule oEL oNonEL namedClasses with
      | none => none
      | some fsSafe =>
        let resCls := namedClasses.filter (!fsSafe.cls.contains ·)
        if resCls.isEmpty then (core ()).map fun (_, _, h) => h
        else
          let (mRes, σRes) := Observability.timed "el_mod.mod_res"
            (fun _ => extractBotModuleFast (oEL ++ oNonEL) { cls := resCls, obj := [], data := [] })
            (fun r => [("res_cls", .nat resCls.length), ("res_axs", .nat r.1.length)])
          if mRes.length * 4 ≥ (oEL.length + oNonEL0.length) * 3 then none
          else
            match core () with
            | none => none
            | some (_, cert, elCompact) =>
              if !elCompact.consistent then some elCompact
              else
                let fsRes := ModuleSig.ofSig σRes
                match Observability.timed "el_mod.classify_res"
                    (fun _ => classifyRes mRes (namedClasses.filter (fsRes.cls.contains ·)))
                    (fun r => [("answered", .bool r.isSome)]) with
                | none => none
                | some resHier =>
                  if !resHier.consistent then
                    some (.inconsistent namedClasses.toArray elCompact.classIds)
                  else
                    some (mergeResidual cert elCompact resHier fsSafe.cls namedClasses numWorkers)

end Sabrina.OWL2.ELCoreModular
