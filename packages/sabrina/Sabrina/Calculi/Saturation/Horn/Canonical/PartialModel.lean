import Sabrina.Calculi.Saturation.Horn.Canonical.Builder

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

/-! ### 7. Nearly-Horn Partial-Model ⊥-Locality Refutation (`checkCBPartialModel`) -/

/-- Parallel kernel-verified partial-model checker for `o` on `CBCanonicalModel`
    restricted to signature `fs`:
    every axiom of `o` must either be syntactically ⊥-local w.r.t. `fs` (hence holds
    vacuously on `restrictToSig m fs.toSig`) or have its entire signature inside `fs`
    and hold on `m` (`checkCBAxiom m ax = true`). -/
def checkCBPartialModel (o : Ontology) (m : CBCanonicalModel) (fs : ModuleExtraction.ModuleSig)
    (numWorkers : Nat := 8) : Bool :=
  let axArr := o.toArray
  checkAdjConsistent m numWorkers &&
  allRangePar axArr.size (fun idx =>
    match axArr[idx]? with
    | some ax =>
      ModuleExtraction.isBotLocalAxiomFast fs ax ||
      (fs.coversSig (Profile.axiomSig ax) && checkCBAxiom m ax)
    | none => false) numWorkers

/-- Headline soundness theorem for `checkCBPartialModel`:
    if `checkCBPartialModel o m fs w = true`, then restricting `m` to `fs.toSig`
    defines a valid OWL 2 Direct Semantics model of the ENTIRE ontology `o`
    for arbitrary `DatatypeMap`. -/
theorem checkCBPartialModel_sound {dm : DatatypeMap} {o : Ontology} {m : CBCanonicalModel}
    {fs : ModuleExtraction.ModuleSig} {numWorkers : Nat}
    (hcheck : checkCBPartialModel o m fs numWorkers = true) :
    ∃ hne : 0 < m.numNodes,
      satisfies (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig) o := by
  unfold checkCBPartialModel at hcheck
  simp only [Bool.and_eq_true, allRangePar_iff] at hcheck
  obtain ⟨hadj, haxs⟩ := hcheck
  have hne : 0 < m.numNodes := by
    unfold checkAdjConsistent at hadj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
    exact hadj.1.1.1
  refine ⟨hne, fun ax hax => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hax
  have hidx' : idx < o.toArray.size := by simpa using hidx
  have hchk := haxs idx hidx'
  have hget : o.toArray[idx]? = some o[idx] := by
    rw [Array.getElem?_eq_getElem hidx']; rfl
  rw [hget] at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk
  rcases hchk with hloc | ⟨hcov, haxm⟩
  · rw [ModuleExtraction.isBotLocalAxiomFast_eq] at hloc
    exact Profile.isBotLocalAxiom_sound (m.toInterpretation dm hne) fs.toSig hloc
  · have hsub := (ModuleExtraction.ModuleSig.coversSig_iff fs (Profile.axiomSig o[idx])).mp hcov
    exact (Profile.restrictToSig_axiomHolds (m.toInterpretation dm hne) hsub).mpr
      (checkCBAxiom_sound hadj hne haxm)

/-- Counterexample refutation theorem for partial CB models:
    any witness node `x < m.numNodes` where `a` holds in `restrictToSig m fs.toSig`
    and `b` does not hold (either `b = nothing`, `b ∉ fs`, or `m.hasCls b x = false`)
    soundly refutes `o ⊨ a ⊑ b`. -/
theorem checkCBPartialModel_counter_sub {dm : DatatypeMap} {o : Ontology} {m : CBCanonicalModel}
    {fs : ModuleExtraction.ModuleSig} {numWorkers : Nat}
    (hcheck : checkCBPartialModel o m fs numWorkers = true)
    {a b : IRI} {x : Nat} (hx : x < m.numNodes)
    (haSig : a = thing ∨ (a ≠ nothing ∧ fs.hasCls a = true))
    (ha : m.hasCls a x = true)
    (hb : b ≠ thing ∧ (b = nothing ∨ fs.hasCls b = false ∨ m.hasCls b x = false)) :
    ¬ Entails dm o [.subClassOf (.named a) (.named b)] := by
  obtain ⟨hne, hsat⟩ := checkCBPartialModel_sound (dm := dm) hcheck
  intro hent
  obtain ⟨assign, hq⟩ := hent (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig)
    (satisfies_models hsat)
  have haHolds : classHolds ((Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig).withAnonymous assign)
      ⟨x, hx⟩ (.named a) := by
    simp only [classHolds, Interpretation.withAnonymous, Profile.restrictToSig]
    rcases haSig with rfl | ⟨han, has⟩
    · simp
    · by_cases hat : a = thing
      · simp [hat]
      · rw [ModuleExtraction.ModuleSig.hasCls_eq] at has
        simp [hat, han, has]
        exact ha
  have hbHolds := hq _ (List.mem_singleton.mpr rfl) ⟨x, hx⟩ haHolds
  simp only [classHolds, Interpretation.withAnonymous, Profile.restrictToSig] at hbHolds
  obtain ⟨hbt, hbRest⟩ := hb
  simp only [hbt, ↓reduceIte] at hbRest hbHolds
  rcases hbRest with rfl | hbf | hbm
  · simp at hbHolds
  · rw [ModuleExtraction.ModuleSig.hasCls_eq] at hbf
    by_cases hbn : b = nothing
    · simp [hbn] at hbHolds
    · simp [hbn, hbf] at hbHolds
  · by_cases hbn : b = nothing
    · simp [hbn] at hbHolds
    · simp only [hbn, ↓reduceIte] at hbHolds
      split at hbHolds
      · change m.hasCls b x = true at hbHolds
        rw [hbm] at hbHolds
        cases hbHolds
      · exact hbHolds

/-- Satisfiability witness theorem for partial CB models:
    any class `a` in `fs` (or `owl:Thing`) holding at `x < m.numNodes` in `m`
    is proved satisfiable in `o` (`o ⊭ a ⊑ owl:Nothing`). -/
theorem checkCBPartialModel_witness_sat {dm : DatatypeMap} {o : Ontology} {m : CBCanonicalModel}
    {fs : ModuleExtraction.ModuleSig} {numWorkers : Nat}
    (hcheck : checkCBPartialModel o m fs numWorkers = true)
    {a : IRI} {x : Nat} (hx : x < m.numNodes)
    (haSig : a = thing ∨ (a ≠ nothing ∧ fs.hasCls a = true))
    (ha : m.hasCls a x = true) :
    ¬ Entails dm o [.subClassOf (.named a) (.named nothing)] :=
  checkCBPartialModel_counter_sub hcheck hx haSig ha ⟨by simp [thing, nothing], Or.inl rfl⟩

theorem checkCBPartialModel_workers_eq (o : Ontology) (m : CBCanonicalModel)
    (fs : ModuleExtraction.ModuleSig) (w : Nat) :
    checkCBPartialModel o m fs w = checkCBPartialModel o m fs 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkCBPartialModel, Bool.and_eq_true, checkAdjConsistent_workers_eq, allRangePar_iff]

private def mapListChunks {α β : Type} (chunk : Nat) (f : α → β) :
    Nat → List α → List (Task (List β))
  | 0, xs => [Task.pure (xs.map f)]
  | _ + 1, [] => []
  | workers + 1, x :: xs =>
    let (front, rest) := (x :: xs).splitAt chunk
    Task.spawn (fun () => front.map f) :: mapListChunks chunk f workers rest

private theorem mapListChunks_get {α β : Type} (chunk : Nat) (f : α → β)
    (workers : Nat) (xs : List α) :
    (mapListChunks chunk f workers xs).flatMap Task.get = xs.map f := by
  induction workers generalizing xs with
  | zero => simp [mapListChunks]
  | succ workers ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [mapListChunks, List.splitAt_eq, List.flatMap_cons, Task.spawn, ih]
      rw [← List.map_append, List.take_append_drop]

def mapListPar {α β : Type} (workers : Nat) (f : α → β) (xs : List α) : List β :=
  if workers ≤ 1 || xs.length ≤ 1 then xs.map f
  else
    let count := min workers xs.length
    let chunk := (xs.length + count - 1) / count
    (mapListChunks chunk f count xs).flatMap Task.get

theorem mapListPar_eq {α β : Type} (workers : Nat) (f : α → β) (xs : List α) :
    mapListPar workers f xs = xs.map f := by
  unfold mapListPar
  split
  · rfl
  · exact mapListChunks_get ..

inductive SigSym where
  | cls (iri : IRI)
  | obj (iri : IRI)
  | data (iri : IRI)
  deriving BEq, Hashable

def symDeg (idx : ModuleExtraction.LocalityIndex) : SigSym → Nat
  | .cls c => (idx.clsIdx.getD c #[]).size
  | .obj r => (idx.objIdx.getD r #[]).size
  | .data p => (idx.dataIdx.getD p #[]).size

def pickCheaper (a b : Option (Nat × List SigSym)) : Option (Nat × List SigSym) :=
  match a, b with
  | some (ca, sa), some (cb, sb) => if ca ≤ cb then some (ca, sa) else some (cb, sb)
  | some x, none => some x
  | none, some y => some y
  | none, none => none

def combinePlans (a b : Option (Nat × List SigSym)) : Option (Nat × List SigSym) :=
  match a, b with
  | some (ca, sa), some (cb, sb) => some (ca + cb, sa ++ sb)
  | _, _ => none

def planBotObj (idx : ModuleExtraction.LocalityIndex) (fs : ModuleExtraction.ModuleSig)
    (r : ObjectProperty) : Option (Nat × List SigSym) :=
  let iri := Profile.objPropIRI r
  if iri == bottomObjectProperty then some (0, [])
  else if iri == topObjectProperty then none
  else if !fs.hasObj iri then some (0, [])
  else some (symDeg idx (.obj iri) + 1, [.obj iri])

private def planBotData (idx : ModuleExtraction.LocalityIndex) (fs : ModuleExtraction.ModuleSig)
    (p : IRI) : Option (Nat × List SigSym) :=
  if p == bottomDataProperty then some (0, [])
  else if p == topDataProperty then none
  else if !fs.hasData p then some (0, [])
  else some (symDeg idx (.data p) + 1, [.data p])

mutual
  private def planBotExpr (idx : ModuleExtraction.LocalityIndex) (fs : ModuleExtraction.ModuleSig) :
      ClassExpr → Option (Nat × List SigSym)
    | .named c =>
      if c == nothing then some (0, [])
      else if c == thing then none
      else if !fs.hasCls c then some (0, [])
      else some (symDeg idx (.cls c) + 1, [.cls c])
    | .complement c => planTopExpr idx fs c
    | .intersection a b => pickCheaper (planBotExpr idx fs a) (planBotExpr idx fs b)
    | .union a b => combinePlans (planBotExpr idx fs a) (planBotExpr idx fs b)
    | .oneOf inds => if inds.isEmpty then some (0, []) else none
    | .objectSome r c => pickCheaper (planBotObj idx fs r) (planBotExpr idx fs c)
    | .objectAll _ _ => none
    | .objectValue r _ => planBotObj idx fs r
    | .objectSelf r => planBotObj idx fs r
    | .objectMin n r c =>
      if n > 0 then pickCheaper (planBotObj idx fs r) (planBotExpr idx fs c) else none
    | .objectMax _ _ _ => none
    | .objectExact n r c =>
      if n > 0 then pickCheaper (planBotObj idx fs r) (planBotExpr idx fs c) else none
    | .dataSome p _ | .dataValue p _ => planBotData idx fs p
    | .dataAll _ _ => none
    | .dataMin n p _ | .dataExact n p _ => if n > 0 then planBotData idx fs p else none
    | .dataMax _ _ _ => none

  private def planTopExpr (idx : ModuleExtraction.LocalityIndex) (fs : ModuleExtraction.ModuleSig) :
      ClassExpr → Option (Nat × List SigSym)
    | .named c => if c == thing then some (0, []) else none
    | .complement c => planBotExpr idx fs c
    | .intersection a b => combinePlans (planTopExpr idx fs a) (planTopExpr idx fs b)
    | .union a b => pickCheaper (planTopExpr idx fs a) (planTopExpr idx fs b)
    | .oneOf _ | .objectSome _ _ | .objectValue _ _ | .objectSelf _ | .objectExact _ _ _
    | .dataSome _ _ | .dataValue _ _ | .dataExact _ _ _ => none
    | .objectAll r c => pickCheaper (planBotObj idx fs r) (planTopExpr idx fs c)
    | .objectMin n _ _ => if n == 0 then some (0, []) else none
    | .objectMax _ r c => pickCheaper (planBotObj idx fs r) (planBotExpr idx fs c)
    | .dataAll p _ | .dataMax _ p _ => planBotData idx fs p
    | .dataMin n _ _ => if n == 0 then some (0, []) else none
end

def planAtMostOne (plans : List (Option (Nat × List SigSym))) : Option (Nat × List SigSym) := Id.run do
  let mut noneCount : Nat := 0
  let mut maxCost : Nat := 0
  let mut maxIdx : Nat := 0
  let mut idxPos : Nat := 0
  let arr := plans.toArray
  for p in arr do
    match p with
    | none => noneCount := noneCount + 1
    | some (c, _) =>
      if c ≥ maxCost then
        maxCost := c
        maxIdx := idxPos
    idxPos := idxPos + 1
  if noneCount ≥ 2 then return none
  let mut totalCost : Nat := 0
  let mut syms : List SigSym := []
  for i in [0:arr.size] do
    let skip := if noneCount == 1 then arr[i]!.isNone else i == maxIdx
    if !skip then
      match arr[i]! with
      | none => return none
      | some (c, s) =>
        totalCost := totalCost + c
        syms := s ++ syms
  return some (totalCost, syms)

private def planBotLocalAxiom (idx : ModuleExtraction.LocalityIndex) (fs : ModuleExtraction.ModuleSig) :
    Axiom → Option (Nat × List SigSym)
  | .subClassOf a b => pickCheaper (planBotExpr idx fs a) (planTopExpr idx fs b)
  | .equivalentClasses cs =>
    let allBot := cs.foldl (fun acc c => combinePlans acc (planBotExpr idx fs c)) (some (0, []))
    let allTop := cs.foldl (fun acc c => combinePlans acc (planTopExpr idx fs c)) (some (0, []))
    pickCheaper allBot allTop
  | .disjointClasses cs => planAtMostOne (cs.map (planBotExpr idx fs))
  | .disjointUnion h cs =>
    cs.foldl (fun acc c => combinePlans acc (planBotExpr idx fs c)) (planBotExpr idx fs (.named h))
  | .subObjectProperty r s =>
    if Profile.isTopObjProp s then some (0, []) else planBotObj idx fs r
  | .subObjectPropertyChain rs s =>
    if Profile.isTopObjProp s then some (0, [])
    else rs.foldl (fun acc r => pickCheaper acc (planBotObj idx fs r)) none
  | .equivalentObjectProperties rs =>
    if rs.all Profile.isTopObjProp then some (0, [])
    else rs.foldl (fun acc r => combinePlans acc (planBotObj idx fs r)) (some (0, []))
  | .disjointObjectProperties rs => planAtMostOne (rs.map (planBotObj idx fs))
  | .inverseObjectProperties r s =>
    if Profile.isTopObjProp r && Profile.isTopObjProp s then some (0, [])
    else combinePlans (planBotObj idx fs r) (planBotObj idx fs s)
  | .objectPropertyDomain r c | .objectPropertyRange r c =>
    pickCheaper (planBotObj idx fs r) (planTopExpr idx fs c)
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r
  | .irreflexiveObjectProperty r | .symmetricObjectProperty r
  | .asymmetricObjectProperty r | .transitiveObjectProperty r =>
    planBotObj idx fs r
  | .reflexiveObjectProperty r =>
    if Profile.isTopObjProp r then some (0, []) else none
  | .subDataProperty r s =>
    if s == topDataProperty then some (0, []) else planBotData idx fs r
  | .equivalentDataProperties rs =>
    if rs.all (· == topDataProperty) then some (0, [])
    else rs.foldl (fun acc p => combinePlans acc (planBotData idx fs p)) (some (0, []))
  | .disjointDataProperties rs => planAtMostOne (rs.map (planBotData idx fs))
  | .dataPropertyDomain r c =>
    pickCheaper (planBotData idx fs r) (planTopExpr idx fs c)
  | .dataPropertyRange r _ | .functionalDataProperty r => planBotData idx fs r
  | .hasKey c rs ds =>
    let p0 := planBotExpr idx fs c
    let p1 := rs.foldl (fun acc r => pickCheaper acc (planBotObj idx fs r)) p0
    ds.foldl (fun acc p => pickCheaper acc (planBotData idx fs p)) p1
  | .classAssertion c _ => planTopExpr idx fs c
  | .objectAssertion r _ _ => if Profile.isTopObjProp r then some (0, []) else none
  | .negativeObjectAssertion r _ _ => planBotObj idx fs r
  | .dataAssertion p _ _ => if p == topDataProperty then some (0, []) else none
  | .negativeDataAssertion p _ _ => planBotData idx fs p
  | .datatypeDefinition _ _ | .sameIndividuals _ | .differentIndividuals _ => none

/-- Compute a maximal clean sub-signature `fs` of `idx` in $O(|O|)$ time such that
    every axiom failing `axOk` (and every axiom losing a symbol from `fs`) becomes
    syntactically ⊥-local w.r.t. `fs`. Untrusted heuristic — independently verified
    by `checkCBPartialModel`. -/
def buildCBPartialSig (idx : ModuleExtraction.LocalityIndex) (axOk : Array Bool) :
    Option ModuleExtraction.ModuleSig := Id.run do
  let n := idx.axioms.size
  if axOk.size != n then return none
  let mut clsSet : Std.HashSet IRI := {}
  for (c, _) in idx.clsIdx do
    clsSet := clsSet.insert c
  let mut objSet : Std.HashSet IRI := {}
  for (r, _) in idx.objIdx do
    objSet := objSet.insert r
  let mut dataSet : Std.HashSet IRI := {}
  for (p, _) in idx.dataIdx do
    dataSet := dataSet.insert p
  let mut fs : ModuleExtraction.ModuleSig := ⟨clsSet, objSet, dataSet⟩
  let mut dropped : Array Bool := Array.replicate n false
  let mut queue : Array Nat := #[]
  for i in [0:n] do
    if !axOk[i]! then
      dropped := dropped.set! i true
      queue := queue.push i
  let mut head : Nat := 0
  while head < queue.size do
    let i := queue[head]!
    head := head + 1
    let some ax := idx.axioms[i]? | continue
    if ModuleExtraction.isBotLocalAxiomFast fs ax then continue
    match planBotLocalAxiom idx fs ax with
    | none => return none
    | some (_, syms) =>
      for sym in syms do
        let mut hits : Array Nat := #[]
        match sym with
        | .cls c =>
          if fs.hasCls c then
            fs := { fs with cls := fs.cls.erase c }
            hits := idx.clsIdx.getD c #[]
        | .obj r =>
          if fs.hasObj r then
            fs := { fs with obj := fs.obj.erase r }
            hits := idx.objIdx.getD r #[]
        | .data p =>
          if fs.hasData p then
            fs := { fs with data := fs.data.erase p }
            hits := idx.dataIdx.getD p #[]
        for j in hits do
          if j < n && !dropped[j]! then
            dropped := dropped.set! j true
            if let some axj := idx.axioms[j]? then
              if !ModuleExtraction.isBotLocalAxiomFast fs axj then
                queue := queue.push j
      if !ModuleExtraction.isBotLocalAxiomFast fs ax then
        return none
  if fs.cls.isEmpty then return none
  return some fs

def hasUnsupportedAlwaysNonLocal (idx : ModuleExtraction.LocalityIndex) : Bool :=
  idx.alwaysNonLocal.any fun i =>
    match idx.axioms[i]? with
    | some (.classAssertion ..) | some (.objectAssertion ..) | some (.dataAssertion ..)
    | some (.sameIndividuals ..) | some (.differentIndividuals ..)
    | some (.datatypeDefinition ..) => true
    | _ => false


end Sabrina.OWL2.HornCB
