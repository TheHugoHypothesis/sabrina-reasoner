import Sabrina.Calculi.Saturation.Horn.Canonical.DisjointPartial

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

/-- Headline soundness theorem for `checkCBDisjointPartialModel`:
    given ANY base model `base ⊨ o` (certified by consistency `Satisfiable dm o`),
    the disjoint union `base ⊕ restrictToSig(m, fs)` satisfies EVERY axiom of `o`
    (including ABox assertions, nominals, `HasKey`, and datatype axioms). -/
theorem checkCBDisjointPartialModel_sound {dm : DatatypeMap} {o : Ontology}
    {m : CBCanonicalModel} {fs : ModuleExtraction.ModuleSig} {numWorkers : Nat}
    (hcheck : checkCBDisjointPartialModel o m fs numWorkers = true)
    (base : Interpretation dm) (hbase : satisfies base o) :
    ∃ hne : 0 < m.numNodes, satisfies (disjointUnionInterp base m hne fs) o := by
  unfold checkCBDisjointPartialModel at hcheck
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
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
  obtain ⟨hnt, hrest⟩ := hchk
  rcases hrest with hloc | ⟨⟨hi, hcov⟩, haxm⟩
  · exact disjointUnion_axiom_rightLocal base m hne fs hnt hloc (hbase o[idx] hax)
  · have hsub := (ModuleExtraction.ModuleSig.coversSig_iff fs (Profile.axiomSig o[idx])).mp hcov
    have hr := (Profile.restrictToSig_axiomHolds (m.toInterpretation dm hne) hsub).mpr
      (checkCBAxiom_sound hadj hne haxm)
    exact disjointUnion_axiom_checked base m hne fs hnt hi (hbase o[idx] hax) hr

/-- Counterexample refutation theorem for disjoint-union TBox+ABox CB partial models:
    for any consistent ontology `o` passing `checkCBDisjointPartialModel o m fs w`,
    a witness node `x < m.numNodes` separating `a` (in `fs`) from `b` soundly refutes
    `o ⊨ a ⊑ b`. -/
theorem checkCBDisjointPartialModel_counter_sub {dm : DatatypeMap} {o : Ontology}
    {m : CBCanonicalModel} {fs : ModuleExtraction.ModuleSig} {numWorkers : Nat}
    (hcheck : checkCBDisjointPartialModel o m fs numWorkers = true)
    (hsat : Satisfiable dm o)
    {a b : IRI} {x : Nat} (hx : x < m.numNodes)
    (haSig : a = thing ∨ (a ≠ nothing ∧ fs.hasCls a = true))
    (ha : m.hasCls a x = true)
    (hb : b ≠ thing ∧ (b = nothing ∨ fs.hasCls b = false ∨ m.hasCls b x = false)) :
    ¬ Entails dm o [.subClassOf (.named a) (.named b)] := by
  obtain ⟨i0, assign0, hsat0⟩ := hsat
  obtain ⟨hne, hsatU⟩ := checkCBDisjointPartialModel_sound hcheck (i0.withAnonymous assign0) hsat0
  intro hent
  obtain ⟨assign, hq⟩ := hent (disjointUnionInterp (i0.withAnonymous assign0) m hne fs)
    (satisfies_models hsatU)
  have haHolds : classHolds ((disjointUnionInterp (i0.withAnonymous assign0) m hne fs).withAnonymous assign)
      (Sum.inr ⟨x, hx⟩) (.named a) := by
    simp only [classHolds, Interpretation.withAnonymous, disjointUnionInterp, Profile.restrictToSig]
    rcases haSig with rfl | ⟨han, has⟩
    · simp
    · by_cases hat : a = thing
      · simp [hat]
      · rw [ModuleExtraction.ModuleSig.hasCls_eq] at has
        simp [hat, han, has]
        exact ha
  have hbHolds := hq _ (List.mem_singleton.mpr rfl) (Sum.inr ⟨x, hx⟩) haHolds
  simp only [classHolds, Interpretation.withAnonymous, disjointUnionInterp, Profile.restrictToSig] at hbHolds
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

/-- Satisfiability witness theorem for disjoint-union TBox+ABox CB partial models. -/
theorem checkCBDisjointPartialModel_witness_sat {dm : DatatypeMap} {o : Ontology}
    {m : CBCanonicalModel} {fs : ModuleExtraction.ModuleSig} {numWorkers : Nat}
    (hcheck : checkCBDisjointPartialModel o m fs numWorkers = true)
    (hsat : Satisfiable dm o)
    {a : IRI} {x : Nat} (hx : x < m.numNodes)
    (haSig : a = thing ∨ (a ≠ nothing ∧ fs.hasCls a = true))
    (ha : m.hasCls a x = true) :
    ¬ Entails dm o [.subClassOf (.named a) (.named nothing)] :=
  checkCBDisjointPartialModel_counter_sub hcheck hsat hx haSig ha ⟨by simp [thing, nothing], Or.inl rfl⟩

theorem checkCBDisjointPartialModel_workers_eq (o : Ontology) (m : CBCanonicalModel)
    (fs : ModuleExtraction.ModuleSig) (w : Nat) :
    checkCBDisjointPartialModel o m fs w = checkCBDisjointPartialModel o m fs 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkCBDisjointPartialModel, Bool.and_eq_true, checkAdjConsistent_workers_eq, allRangePar_iff]

mutual
  private def planRightZeroExpr (idx : ModuleExtraction.LocalityIndex) (fs : ModuleExtraction.ModuleSig) :
      ClassExpr → Option (Nat × List SigSym)
    | .named c =>
      if c == nothing then some (0, [])
      else if c == thing then none
      else if !fs.hasCls c then some (0, [])
      else some (symDeg idx (.cls c) + 1, [.cls c])
    | .complement c => planRightTopExpr idx fs c
    | .intersection a b => pickCheaper (planRightZeroExpr idx fs a) (planRightZeroExpr idx fs b)
    | .union a b => combinePlans (planRightZeroExpr idx fs a) (planRightZeroExpr idx fs b)
    | .oneOf _ => some (0, [])
    | .objectSome r c => pickCheaper (planBotObj idx fs r) (planRightZeroExpr idx fs c)
    | .objectAll _ _ => none
    | .objectValue r _ => if objPropNotTop r then some (0, []) else none
    | .objectSelf r => planBotObj idx fs r
    | .objectMin n r c =>
      if n > 0 then pickCheaper (planBotObj idx fs r) (planRightZeroExpr idx fs c) else none
    | .objectMax _ _ _ => none
    | .objectExact n r c =>
      if n > 0 then pickCheaper (planBotObj idx fs r) (planRightZeroExpr idx fs c) else none
    | .dataSome p _ | .dataValue p _ => if p != topDataProperty then some (0, []) else none
    | .dataAll _ _ => none
    | .dataMin n p _ | .dataExact n p _ =>
      if n > 0 && p != topDataProperty then some (0, []) else none
    | .dataMax _ _ _ => none

  private def planRightTopExpr (idx : ModuleExtraction.LocalityIndex) (fs : ModuleExtraction.ModuleSig) :
      ClassExpr → Option (Nat × List SigSym)
    | .named c => if c == thing then some (0, []) else none
    | .complement c => planRightZeroExpr idx fs c
    | .intersection a b => combinePlans (planRightTopExpr idx fs a) (planRightTopExpr idx fs b)
    | .union a b => pickCheaper (planRightTopExpr idx fs a) (planRightTopExpr idx fs b)
    | .oneOf _ | .objectSome _ _ | .objectValue _ _ | .objectSelf _ | .objectExact _ _ _
    | .dataSome _ _ | .dataValue _ _ | .dataExact _ _ _ => none
    | .objectAll r c => pickCheaper (planBotObj idx fs r) (planRightTopExpr idx fs c)
    | .objectMin n _ _ => if n == 0 then some (0, []) else none
    | .objectMax _ r c => pickCheaper (planBotObj idx fs r) (planRightZeroExpr idx fs c)
    | .dataAll p _ | .dataMax _ p _ => if p != topDataProperty then some (0, []) else none
    | .dataMin n _ _ => if n == 0 then some (0, []) else none
end

private def planRightLocalAxiom (idx : ModuleExtraction.LocalityIndex) (fs : ModuleExtraction.ModuleSig) :
    Axiom → Option (Nat × List SigSym)
  | .subClassOf a b => pickCheaper (planRightZeroExpr idx fs a) (planRightTopExpr idx fs b)
  | .equivalentClasses cs =>
    let allZero := cs.foldl (fun acc c => combinePlans acc (planRightZeroExpr idx fs c)) (some (0, []))
    let allTop := cs.foldl (fun acc c => combinePlans acc (planRightTopExpr idx fs c)) (some (0, []))
    pickCheaper allZero allTop
  | .disjointClasses cs => planAtMostOne (cs.map (planRightZeroExpr idx fs))
  | .disjointUnion h cs =>
    cs.foldl (fun acc c => combinePlans acc (planRightZeroExpr idx fs c)) (planRightZeroExpr idx fs (.named h))
  | .subObjectProperty r _ => planBotObj idx fs r
  | .subObjectPropertyChain rs _ => rs.foldl (fun acc r => pickCheaper acc (planBotObj idx fs r)) none
  | .equivalentObjectProperties rs =>
    rs.foldl (fun acc r => combinePlans acc (planBotObj idx fs r)) (some (0, []))
  | .disjointObjectProperties rs => planAtMostOne (rs.map (planBotObj idx fs))
  | .inverseObjectProperties r s => combinePlans (planBotObj idx fs r) (planBotObj idx fs s)
  | .objectPropertyDomain r c | .objectPropertyRange r c =>
    pickCheaper (planBotObj idx fs r) (planRightTopExpr idx fs c)
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r
  | .irreflexiveObjectProperty r | .symmetricObjectProperty r
  | .asymmetricObjectProperty r | .transitiveObjectProperty r => planBotObj idx fs r
  | .reflexiveObjectProperty _ => none
  | .subDataProperty _ _ | .equivalentDataProperties _ | .disjointDataProperties _
  | .dataPropertyDomain _ _ | .dataPropertyRange _ _ | .functionalDataProperty _
  | .datatypeDefinition _ _ | .hasKey _ _ _ | .sameIndividuals _ | .differentIndividuals _
  | .classAssertion _ _ | .objectAssertion _ _ _ | .negativeObjectAssertion _ _ _
  | .dataAssertion _ _ _ | .negativeDataAssertion _ _ _ => some (0, [])

/-- Compute a maximal clean sub-signature `fs` for `checkCBDisjointPartialModel` in $O(|O|)$ time:
    ABox assertions, `HasKey`, datatype axioms, and `ObjectOneOf`/`ObjectHasValue` on the right
    component incur zero symbol drops! Independently verified by `checkCBDisjointPartialModel`. -/
def buildCBDisjointPartialSig (idx : ModuleExtraction.LocalityIndex) (axOk : Array Bool) :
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
      if let some ax := idx.axioms[i]? then
        if !isRightLocalAxiomFast fs ax then
          queue := queue.push i
  let mut head : Nat := 0
  while head < queue.size do
    let i := queue[head]!
    head := head + 1
    let some ax := idx.axioms[i]? | continue
    if isRightLocalAxiomFast fs ax then continue
    match planRightLocalAxiom idx fs ax with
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
              if !isRightLocalAxiomFast fs axj then
                queue := queue.push j
      if !isRightLocalAxiomFast fs ax then
        return none
  if fs.cls.isEmpty then return none
  return some fs

private def runPar2 {α β : Type} (workers : Nat) (f : Unit → α) (g : Unit → β) : α × β :=
  if workers ≤ 1 then (f (), g ())
  else
    let t := Task.spawn g
    let a := f ()
    (a, t.get)

private theorem runPar2_eq {α β : Type} (workers : Nat) (f : Unit → α) (g : Unit → β) :
    runPar2 workers f g = (f (), g ()) := by
  unfold runPar2
  split <;> rfl

private def exprHasPosUnion : ClassExpr → Bool
  | .union a b => a != .named nothing && b != .named nothing
  | .intersection a b => exprHasPosUnion a || exprHasPosUnion b
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c => exprHasPosUnion c
  | _ => false

private def axiomHasPosUnion : Axiom → Bool
  | .subClassOf _ b => exprHasPosUnion b
  | .equivalentClasses cs => cs.any exprHasPosUnion
  | _ => false

private def strengthenPos (pickFirst : Bool) : ClassExpr → ClassExpr
  | .intersection a b => .intersection (strengthenPos pickFirst a) (strengthenPos pickFirst b)
  | .union a b =>
    if a == .named nothing then strengthenPos pickFirst b
    else if b == .named nothing then strengthenPos pickFirst a
    else if pickFirst then strengthenPos pickFirst a else strengthenPos pickFirst b
  | .objectSome r c => .objectSome r (strengthenPos pickFirst c)
  | .objectAll r c => .objectAll r (strengthenPos pickFirst c)
  | .objectMin n r c => .objectMin n r (strengthenPos pickFirst c)
  | c => c

private def strengthenOnt (pickFirst : Bool) (o : Ontology) : Ontology :=
  o.flatMap fun
    | .subClassOf a b => [.subClassOf a (strengthenPos pickFirst b)]
    | .equivalentClasses [c0, c1] =>
      [.subClassOf c0 (strengthenPos pickFirst c1), .subClassOf c1 (strengthenPos pickFirst c0)]
    | ax => [ax]

private def flattenUnionExpr : ClassExpr → List ClassExpr
  | .union a b => flattenUnionExpr a ++ flattenUnionExpr b
  | .named c => if c == nothing then [] else [.named c]
  | e => [e]

private def flattenConjExpr : ClassExpr → List ClassExpr
  | .intersection a b => flattenConjExpr a ++ flattenConjExpr b
  | .named c => if c == thing then [] else [.named c]
  | e => [e]

/-- Append a private copy of the subtree below `root` to depth `depth`. Each copy keeps
    its original's classes. Edges from a copy at the depth limit go to the original
    shared nodes. Returns the extended model and the index of the copied root. The
    result is untrusted like every repair input. -/
def addPrivateTree (m0 : CBCanonicalModel) (root depth : Nat)
    (labelsOf : Nat → Option (Std.HashSet IRI) := fun _ => none) :
    CBCanonicalModel × Nat := Id.run do
  let copyLabels (u : Nat) : Std.HashSet IRI := (labelsOf u).getD m0.nodeClasses[u]!
  let mut nc := m0.nodeClasses
  let mut oa := m0.outAdj
  let mut ia := m0.inAdj
  let addEdge := fun (p : IRI) (u v : Nat)
      (oa ia : Array (Std.HashMap IRI (Array Nat))) =>
    (oa.modify u fun mp => mp.alter p (fun o => some ((o.getD #[]).push v)),
     ia.modify v fun mp => mp.alter p (fun o => some ((o.getD #[]).push u)))
  let newRoot := nc.size
  nc := nc.push (copyLabels root)
  oa := oa.push {}
  ia := ia.push {}
  -- (copy, original, remaining depth)
  let mut queue : Array (Nat × Nat × Nat) := #[(newRoot, root, depth)]
  let mut head := 0
  while head < queue.size && nc.size < m0.numNodes + 4096 do
    let (copy, orig, d) := queue[head]!
    head := head + 1
    for (p, ys) in (m0.outAdj[orig]!).toList do
      for y in ys do
        if d > 0 && y != orig then
          let fresh := nc.size
          nc := nc.push (copyLabels y)
          oa := oa.push {}
          ia := ia.push {}
          (oa, ia) := addEdge p copy fresh oa ia
          queue := queue.push (fresh, y, d - 1)
        else
          (oa, ia) := addEdge p copy (if y == orig then copy else y) oa ia
  return ({ m0 with numNodes := nc.size, nodeClasses := nc, outAdj := oa, inAdj := ia }, newRoot)

/-- Untrusted post-pass repair on a `CBCanonicalModel` for nearly-Horn ontologies with
    multi-way positive unions (`owl:unionOf`), qualified cardinality restrictions
    (`ObjectMinCardinality n` / `ObjectExactCardinality n`), and complex `EquivalentClasses`
    definitions. All resulting models are independently kernel-verified by `checkCBCanonicalModel`,
    `checkCBDisjointPartialModel`, or `checkCBPartialModel`. -/
def repairCBCanonicalModel (o : Ontology)
    (subs : List (IRI × IRI)) (m0 : CBCanonicalModel) (wmap : Std.HashMap IRI Nat)
    (preferAlt : Bool := false) (avoid : Std.HashMap Nat (Std.HashSet IRI) := {})
    (privateFrom : Nat := 0) :
    CBCanonicalModel × Std.HashMap IRI Nat := Id.run do
  if m0.numNodes == 0 then return (m0, wmap)
  -- `avoid` maps a node to classes the repair should keep off it, so the repaired model
  -- can still separate them from that node's classes. Derived restrictions spread only to
  -- nodes numbered `privateFrom` or above (a private subtree), leaving shared nodes to the
  -- ordinary repair. Choices that break a restriction are skipped; validity is decided by
  -- the model checker as usual.
  let mut supMap : Std.HashMap IRI (Array IRI) := {}
  for (a, b) in subs do
    supMap := supMap.alter a (fun o => some ((o.getD #[]).push b))

  let mut disjMap : Std.HashMap IRI (Std.HashSet IRI) := {}
  for ax in o do
    match ax with
    | .disjointClasses cs =>
      let names := cs.filterMap fun | .named c => some c | _ => none
      for a in names do
        for b in names do
          if a != b then
            disjMap := disjMap.alter a (fun o => some ((o.getD {}).insert b))
    | .subClassOf (.intersection (.named a) (.named b)) (.named c) =>
      if c == nothing then
        disjMap := disjMap.alter a (fun o => some ((o.getD {}).insert b))
        disjMap := disjMap.alter b (fun o => some ((o.getD {}).insert a))
    | _ => pure ()

  let mut disjObls : Array (IRI × List IRI) := #[]
  let mut cardObls : Array (IRI × Nat × ObjectProperty × IRI × Bool) := #[]
  let mut eqDefs : Array (IRI × ClassExpr) := #[]
  let mut selfPairs : Array (IRI × IRI) := #[]
  let mut rSub : List (ObjectProperty × ObjectProperty) := []
  let mut rChains : List (List ObjectProperty × ObjectProperty) := []

  for ax in o do
    match ax with
    | .subClassOf (.named a) (.objectSelf r) =>
      selfPairs := selfPairs.push (a, Profile.objPropIRI r)
    | .subClassOf (.named a) rhs =>
      let ds := flattenUnionExpr rhs
      if ds.length ≥ 2 then
        let names := ds.filterMap fun | .named d => some d | _ => none
        if !names.isEmpty then disjObls := disjObls.push (a, names)
      for part in flattenConjExpr rhs do
        match part with
        | .objectMin n r (.named c) => if n ≥ 2 then cardObls := cardObls.push (a, n, r, c, false)
        | .objectExact n r (.named c) => if n ≥ 1 then cardObls := cardObls.push (a, n, r, c, true)
        | _ => pure ()
    | .equivalentClasses [.named a, .objectSelf r] | .equivalentClasses [.objectSelf r, .named a] =>
      selfPairs := selfPairs.push (a, Profile.objPropIRI r)
    | .equivalentClasses [.named a, rhs] | .equivalentClasses [rhs, .named a] =>
      eqDefs := eqDefs.push (a, rhs)
      let ds := flattenUnionExpr rhs
      if ds.length ≥ 2 then
        let names := ds.filterMap fun | .named d => some d | _ => none
        if !names.isEmpty then disjObls := disjObls.push (a, names)
      for part in flattenConjExpr rhs do
        match part with
        | .objectMin n r (.named c) => if n ≥ 2 then cardObls := cardObls.push (a, n, r, c, false)
        | .objectExact n r (.named c) => if n ≥ 1 then cardObls := cardObls.push (a, n, r, c, true)
        | _ => pure ()
    | .subObjectProperty r s => rSub := (r, s) :: rSub
    | .equivalentObjectProperties rs =>
      match rs with
      | [] | [_] => pure ()
      | r0 :: rest => for r in rest do rSub := (r0, r) :: (r, r0) :: rSub
    | .inverseObjectProperties r s => rSub := (r, s.converse) :: (s, r.converse) :: rSub
    | .symmetricObjectProperty r => rSub := (r, r.converse) :: rSub
    | .transitiveObjectProperty r => rChains := ([r, r], r) :: rChains
    | .subObjectPropertyChain rs s =>
      match rs with
      | [] => pure ()
      | [r] => rSub := (r, s) :: rSub
      | _ => rChains := (rs, s) :: rChains
    | _ => pure ()

  if disjObls.isEmpty && cardObls.isEmpty && eqDefs.isEmpty then return (m0, wmap)

  -- Specific fillers first so subclass `exact n` obligations populate before superclass `exact n`
  cardObls := cardObls.qsort fun a b =>
    (supMap.getD a.2.2.2.1 #[]).size > (supMap.getD b.2.2.2.1 #[]).size

  let mut nodeClasses := m0.nodeClasses
  let mut outAdj := m0.outAdj
  let mut inAdj := m0.inAdj
  let mut edgeSet : Std.HashSet (IRI × Nat × Nat) := {}
  let mut roleEdgeCnt : Std.HashMap IRI Nat := {}
  let mut cappedRoles : Std.HashSet IRI := {}
  let mut activeOut : Std.HashMap IRI (Array Nat) := {}
  let mut activeIn : Std.HashMap IRI (Array Nat) := {}
  for u in [0:m0.numNodes] do
    for (p, ys) in (outAdj[u]!).toList do
      if !ys.isEmpty then activeOut := activeOut.alter p (fun o => some ((o.getD #[]).push u))
      for v in ys do
        edgeSet := edgeSet.insert (p, u, v)
        roleEdgeCnt := roleEdgeCnt.insert p (roleEdgeCnt.getD p 0 + 1)
    for (p, xs) in (inAdj[u]!).toList do
      if !xs.isEmpty then activeIn := activeIn.alter p (fun o => some ((o.getD #[]).push u))

  let maxEdgesPerRole : Nat := 250000
  let maxTotalEdges : Nat := 1500000
  let addEdge := fun (p : IRI) (u v : Nat)
      (edgeSet : Std.HashSet (IRI × Nat × Nat))
      (roleEdgeCnt : Std.HashMap IRI Nat) (cappedRoles : Std.HashSet IRI)
      (outAdj inAdj : Array (Std.HashMap IRI (Array Nat)))
      (activeOut activeIn : Std.HashMap IRI (Array Nat)) =>
    if edgeSet.size >= maxTotalEdges || cappedRoles.contains p ||
        p == topObjectProperty || p == bottomObjectProperty || edgeSet.contains (p, u, v) then
      (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn)
    else
      let cnt := roleEdgeCnt.getD p 0 + 1
      if cnt > maxEdgesPerRole then
        (edgeSet, roleEdgeCnt, cappedRoles.insert p, outAdj, inAdj, activeOut, activeIn)
      else
        let es1 := edgeSet.insert (p, u, v)
        let hadOut := (outAdj[u]!).contains p
        let hadIn := (inAdj[v]!).contains p
        let oa1 := outAdj.modify u fun m => m.alter p (fun o => some ((o.getD #[]).push v))
        let ia1 := inAdj.modify v fun m => m.alter p (fun o => some ((o.getD #[]).push u))
        let ao1 := if hadOut then activeOut else activeOut.alter p (fun o => some ((o.getD #[]).push u))
        let ai1 := if hadIn then activeIn else activeIn.alter p (fun o => some ((o.getD #[]).push v))
        (es1, roleEdgeCnt.insert p cnt, cappedRoles, oa1, ia1, ao1, ai1)

  let removeEdge := fun (p : IRI) (u v : Nat)
      (edgeSet : Std.HashSet (IRI × Nat × Nat))
      (outAdj inAdj : Array (Std.HashMap IRI (Array Nat))) =>
    if !edgeSet.contains (p, u, v) then (edgeSet, outAdj, inAdj)
    else
      let es1 := edgeSet.erase (p, u, v)
      let oa1 := outAdj.modify u fun m => m.insert p ((m.getD p #[]).filter (· != v))
      let ia1 := inAdj.modify v fun m => m.insert p ((m.getD p #[]).filter (· != u))
      (es1, oa1, ia1)

  let mut subRolesOf : Std.HashMap IRI (Std.HashSet IRI) := {}
  for (r, s) in rSub do
    let pr := Profile.objPropIRI r; let ps := Profile.objPropIRI s
    subRolesOf := subRolesOf.alter ps (fun o => some ((o.getD {}).insert pr))

  let closeRBox := fun
      (edgeSet : Std.HashSet (IRI × Nat × Nat))
      (roleEdgeCnt : Std.HashMap IRI Nat) (cappedRoles : Std.HashSet IRI)
      (outAdj inAdj : Array (Std.HashMap IRI (Array Nat)))
      (activeOut activeIn : Std.HashMap IRI (Array Nat)) => Id.run do
    let mut edgeSet := edgeSet; let mut roleEdgeCnt := roleEdgeCnt; let mut cappedRoles := cappedRoles
    let mut outAdj := outAdj; let mut inAdj := inAdj
    let mut activeOut := activeOut; let mut activeIn := activeIn
    for _round in [0:6] do
      if edgeSet.size >= maxTotalEdges then break
      let beforeSz := edgeSet.size
      for (r, s) in rSub do
        let sp := Profile.objPropIRI s
        if cappedRoles.contains sp || edgeSet.size >= maxTotalEdges then continue
        match r with
        | .named pr =>
          for u in activeOut.getD pr #[] do
            if cappedRoles.contains sp || edgeSet.size >= maxTotalEdges then break
            for v in (outAdj[u]!).getD pr #[] do
              match s with
              | .named ps =>
                (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                  addEdge ps u v edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
              | .inverse ps =>
                (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                  addEdge ps v u edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
        | .inverse pr =>
          for u in activeIn.getD pr #[] do
            if cappedRoles.contains sp || edgeSet.size >= maxTotalEdges then break
            for v in (inAdj[u]!).getD pr #[] do
              match s with
              | .named ps =>
                (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                  addEdge ps u v edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
              | .inverse ps =>
                (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                  addEdge ps v u edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
      for (rs, s) in rChains do
        let sp := Profile.objPropIRI s
        if cappedRoles.contains sp || edgeSet.size >= maxTotalEdges then continue
        match rs with
        | [] => pure ()
        | r0 :: _ =>
          let startNodes : Array Nat := match r0 with
            | .named p0 => activeOut.getD p0 #[]
            | .inverse p0 => activeIn.getD p0 #[]
          for u in startNodes do
            if cappedRoles.contains sp || edgeSet.size >= maxTotalEdges then break
            let mut frontier : Array Nat := #[u]
            for step in rs do
              let mut nextF : Array Nat := #[]
              let mut seenF : Std.HashSet Nat := {}
              for cur in frontier do
                let nbrs : Array Nat := match step with
                  | .named p => (outAdj[cur]!).getD p #[]
                  | .inverse p => (inAdj[cur]!).getD p #[]
                for nxt in nbrs do
                  if !seenF.contains nxt then
                    seenF := seenF.insert nxt
                    nextF := nextF.push nxt
              frontier := nextF
              if frontier.isEmpty then break
            for v in frontier do
              match s with
              | .named ps =>
                (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                  addEdge ps u v edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
              | .inverse ps =>
                (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                  addEdge ps v u edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
      if edgeSet.size == beforeSz then break
    return (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn)

  let buildSortedModel (nc : Array (Std.HashSet IRI))
      (oa ia : Array (Std.HashMap IRI (Array Nat))) : CBCanonicalModel := Id.run do
    let numNodes := nc.size
    let mut clsNodes : Std.HashMap IRI (Array Nat) := {}
    let mut roleOutNodes : Std.HashMap IRI (Array Nat) := {}
    let mut roleInNodes : Std.HashMap IRI (Array Nat) := {}
    let mut oaS := oa
    let mut iaS := ia
    for u in [0:numNodes] do
      for c in nc[u]! do
        clsNodes := clsNodes.alter c (fun o => some ((o.getD #[]).push u))
      let mut om : Std.HashMap IRI (Array Nat) := {}
      for (r, ys) in (oaS[u]!).toList do
        let ds := dedupSortNat ys
        if !ds.isEmpty then
          om := om.insert r ds
          roleOutNodes := roleOutNodes.alter r (fun o => some ((o.getD #[]).push u))
      oaS := oaS.set! u om
      let mut im : Std.HashMap IRI (Array Nat) := {}
      for (r, ys) in (iaS[u]!).toList do
        let ds := dedupSortNat ys
        if !ds.isEmpty then
          im := im.insert r ds
          roleInNodes := roleInNodes.alter r (fun o => some ((o.getD #[]).push u))
      iaS := iaS.set! u im
    return { numNodes := numNodes, nodeClasses := nc, outAdj := oaS, inAdj := iaS,
             clsNodes := clsNodes, roleOutNodes := roleOutNodes, roleInNodes := roleInNodes }

  -- Named universal obligations `x ⊑ ∀p.t`, used when witness edges are copied.
  let mut allObls : Std.HashMap IRI (Array (IRI × IRI)) := {}
  for ax in o do
    match ax with
    | .subClassOf (.named x) (.objectAll (.named p) (.named t)) =>
      allObls := allObls.alter x (fun o => some ((o.getD #[]).push (p, t)))
    | _ => pure ()
  let setsCompat (s1 s2 : Std.HashSet IRI) : Bool :=
    s1.all fun c => !(disjMap.getD c {}).any fun d => s2.contains d

  -- Node-level forbidden classes derived from `avoid`. A node holding `x` must not hold
  -- `avoid[x]`. A forbidden `f ≡ D₁ ⊓ … ⊓ ∃R.E ⊓ …` whose named conjuncts already hold
  -- at `u` forbids `E` on the `R`-successors of `u` (the first existential is chosen),
  -- and a forbidden covering union forbids each named disjunct.
  let mut eqDefMap : Std.HashMap IRI ClassExpr := {}
  for (x, rhs) in eqDefs do
    if !eqDefMap.contains x then eqDefMap := eqDefMap.insert x rhs
  let computeForbid (nc : Array (Std.HashSet IRI))
      (oa ia : Array (Std.HashMap IRI (Array Nat))) : Array (Std.HashSet IRI) := Id.run do
    let n := nc.size
    let mut forbid : Array (Std.HashSet IRI) := Array.replicate n {}
    if avoid.isEmpty then return forbid
    let mut work : Array Nat := #[]
    for (u, bad) in avoid.toList do
      if u < n then
        forbid := forbid.modify u fun s => bad.fold (·.insert ·) s
        work := work.push u
    let mut steps := 0
    while !work.isEmpty && steps < 200000 do
      let u := work.back!
      work := work.pop
      steps := steps + 1
      for f in forbid[u]! do
        match eqDefMap[f]? with
        | none => pure ()
        | some rhs =>
          let ds := (flattenUnionExpr rhs).filterMap fun | .named d => some d | _ => none
          if ds.length ≥ 2 then
            for d in ds do
              if !(forbid[u]!).contains d then
                forbid := forbid.modify u (·.insert d)
                work := work.push u
          else
            let parts := flattenConjExpr rhs
            let named := parts.filterMap fun | .named d => some d | _ => none
            let exist? := parts.findSome? fun
              | .objectSome r (.named e) => some (r, e)
              | _ => none
            if named.all (nc[u]!).contains then
              if let some (r, e) := exist? then
                let succ : Array Nat := match r with
                  | .named p => (oa[u]!).getD p #[]
                  | .inverse p => (ia[u]!).getD p #[]
                for v in succ do
                  if v < n && v ≥ privateFrom && !(forbid[v]!).contains e then
                    forbid := forbid.modify v (·.insert e)
                    work := work.push v
    return forbid
  let hitsForbid (forbid : Array (Std.HashSet IRI)) (u : Nat) (nc : Std.HashSet IRI) : Bool :=
    match forbid[u]? with
    | some bad => bad.any nc.contains
    | none => false

  let maxNodes := m0.numNodes + 8000
  let mut m := m0
  let mut edgesDirty := false
  for outer in [0:12] do
    let mut anyChanged := false
    let beforeEdgeSz := edgeSet.size
    -- (A) Qualified cardinality witness cloning (< n) & load-balanced compatible merging (exact > n)
    for (a, n, r, c, isExact) in cardObls do
      if let some wC := wmap[c]? then
        let curNum := nodeClasses.size
        for u in [0:curNum] do
          if (nodeClasses[u]!).contains a then
            let nbrs : Array Nat := match r with
              | .named p => dedupSortNat ((outAdj[u]!).getD p #[])
              | .inverse p => dedupSortNat ((inAdj[u]!).getD p #[])
            let hits := nbrs.filter fun y => (nodeClasses[y]!).contains c
            let mut cnt := hits.size
            if cnt < n then
              while cnt < n && nodeClasses.size < maxNodes do
                let fresh := nodeClasses.size
                nodeClasses := nodeClasses.push nodeClasses[wC]!
                outAdj := outAdj.push {}
                inAdj := inAdj.push {}
                for (p, ys) in (m0.outAdj[wC]!).toList do
                  for y in ys do
                    (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                      addEdge p fresh y edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
                match r with
                | .named p =>
                  (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                    addEdge p u fresh edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
                | .inverse p =>
                  (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                    addEdge p fresh u edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
                cnt := cnt + 1
                anyChanged := true
            else if isExact && cnt > n && outer >= 1 && nodeClasses.size < maxNodes then
              let p := Profile.objPropIRI r
              let mut buckets : Array (Array Nat) := Array.replicate n #[]
              let mut bucketCls : Array (Std.HashSet IRI) := Array.replicate n {}
              let mut okMerge := true
              let hitsSorted := hits.qsort fun x y => (nodeClasses[x]!).size > (nodeClasses[y]!).size
              for y in hitsSorted do
                let yCls := nodeClasses[y]!
                let mut placed := false
                for bi in [0:n] do
                  if buckets[bi]!.isEmpty then
                    buckets := buckets.set! bi #[y]
                    bucketCls := bucketCls.set! bi yCls
                    placed := true
                    break
                if !placed then
                  let mut bestBi? : Option Nat := none
                  let mut bestScore : Nat := 9999999
                  for bi in [0:n] do
                    if setsCompat bucketCls[bi]! yCls then
                      let mut overlap := 0
                      for cc in yCls do
                        if (bucketCls[bi]!).contains cc then overlap := overlap + 1
                      let score := buckets[bi]!.size * 10000 + overlap
                      if score < bestScore then
                        bestScore := score
                        bestBi? := some bi
                  if let some bi := bestBi? then
                    buckets := buckets.modify bi (·.push y)
                    let mut merged := bucketCls[bi]!
                    for cc in yCls do merged := merged.insert cc
                    bucketCls := bucketCls.set! bi merged
                    placed := true
                if !placed then okMerge := false
              if okMerge then
                let mut relRoles : Array IRI := #[p]
                for sr in subRolesOf.getD p {} do relRoles := relRoles.push sr
                for bi in [0:n] do
                  let fresh := nodeClasses.size
                  nodeClasses := nodeClasses.push bucketCls[bi]!
                  outAdj := outAdj.push {}
                  inAdj := inAdj.push {}
                  for y in buckets[bi]! do
                    for (qp, qys) in (outAdj[y]!).toList do
                      for qy in qys do
                        if !(qy == u && relRoles.contains qp) then
                          (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                            addEdge qp fresh qy edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
                    for sr in subRolesOf.getD p {} do
                      if edgeSet.contains (sr, y, u) then
                        (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                          addEdge sr fresh u edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
                      if edgeSet.contains (sr, u, y) then
                        (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                          addEdge sr u fresh edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
                  match r with
                  | .named rp =>
                    (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                      addEdge rp u fresh edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
                  | .inverse rp =>
                    (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                      addEdge rp fresh u edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
                for y in hits do
                  for rp in relRoles do
                    (edgeSet, outAdj, inAdj) := removeEdge rp u y edgeSet outAdj inAdj
                    (edgeSet, outAdj, inAdj) := removeEdge rp y u edgeSet outAdj inAdj
                anyChanged := true
                edgesDirty := true

    -- (B) Self-loops + RBox closure (only when edges changed)
    for (c, p) in selfPairs do
      for u in [0:nodeClasses.size] do
        if (nodeClasses[u]!).contains c then
          (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
            addEdge p u u edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
    if edgesDirty || edgeSet.size != beforeEdgeSz then
      (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
        closeRBox edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
      edgesDirty := false
    m := buildSortedModel nodeClasses outAdj inAdj

    -- (C) Forward EquivalentClasses closure (copying witness outgoing edges for newly inferred classes)
    let mut eqChanged := false
    let forbid := computeForbid nodeClasses outAdj inAdj
    for (a, rhs) in eqDefs do
      match candidateNodes? m rhs with
      | some cands =>
        for u in cands do
          if !(nodeClasses[u]!).contains a then
            let mut nc1 := (nodeClasses[u]!).insert a
            for s in supMap.getD a #[] do
              if s != thing && s != nothing then nc1 := nc1.insert s
            let added := nc1.toList.filter fun c => !(nodeClasses[u]!).contains c
            let disjointAdd := added.any fun c => (disjMap.getD c {}).any nc1.contains
            if evalClassExpr m u rhs == some true && !disjointAdd &&
                (avoid.isEmpty || !hitsForbid forbid u (added.foldl (·.insert ·) {})) then
              nodeClasses := nodeClasses.set! u nc1
              if let some w := wmap[a]? then
                let ncu := nodeClasses[u]!
                let obls := ncu.fold (fun (acc : Array (IRI × IRI)) x => acc ++ allObls.getD x #[]) #[]
                for (p, ys) in (m0.outAdj[w]!).toList do
                  let need := (obls.filter (·.1 == p)).map (·.2)
                  for y in ys do
                    let missing := need.filter fun t => !(nodeClasses[y]!).contains t
                    if missing.isEmpty || nodeClasses.size ≥ maxNodes then
                      (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                        addEdge p u y edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
                    else
                      -- A private successor that also satisfies the universal obligations of u.
                      let mut ncy := nodeClasses[y]!
                      for t in missing do
                        ncy := ncy.insert t
                        for s in supMap.getD t #[] do
                          if s != thing && s != nothing then ncy := ncy.insert s
                      let fresh := nodeClasses.size
                      nodeClasses := nodeClasses.push ncy
                      outAdj := outAdj.push {}
                      inAdj := inAdj.push {}
                      for (q, zs) in (m0.outAdj[y]!).toList do
                        for z in zs do
                          (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                            addEdge q fresh (if z == y then fresh else z) edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
                      (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                        addEdge p u fresh edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
              eqChanged := true
              anyChanged := true
              edgesDirty := true
      | none => pure ()

    -- (D) Compatible-disjunct repair (preferring minimum out-degree compatible disjunct)
    if !eqChanged then
      for (a, names) in disjObls do
        for u in [0:nodeClasses.size] do
          let nc := nodeClasses[u]!
          if nc.contains a && !(names.any fun d => nc.contains d) then
            let isCompat (d : IRI) : Bool :=
              let sups := (supMap.getD d #[]).push d
              sups.all fun s =>
                let ds := disjMap.getD s {}
                !(ds.any fun x => nc.contains x)
            let outDegOf (d : IRI) : Nat :=
              match wmap[d]? with
              | some w => (m0.outAdj[w]!).size
              | none => 999999
            let mut compatCands : Array (Nat × IRI) := #[]
            for d in names do
              if isCompat d then
                compatCands := compatCands.push (outDegOf d, d)
            -- Only labels the choice would add matter; existing labels stay either way.
            let withSups (d : IRI) : Std.HashSet IRI := Id.run do
              let mut s : Std.HashSet IRI := if nc.contains d then {} else ({} : Std.HashSet IRI).insert d
              for x in supMap.getD d #[] do
                if !nc.contains x then s := s.insert x
              return s
            let sortedCands := (compatCands.qsort fun a b => a.1 < b.1).filter fun (_, d) =>
              avoid.isEmpty || !hitsForbid forbid u (withSups d)
            let bestD? : Option IRI :=
              if preferAlt && sortedCands.size ≥ 2 then some sortedCands[1]!.2
              else sortedCands[0]?.map Prod.snd
            if let some d := bestD? then
              let mut nc1 := nc.insert d
              for s in supMap.getD d #[] do
                if s != thing && s != nothing then nc1 := nc1.insert s
              nodeClasses := nodeClasses.set! u nc1
              if let some w := wmap[d]? then
                let ncu := nodeClasses[u]!
                let obls := ncu.fold (fun (acc : Array (IRI × IRI)) x => acc ++ allObls.getD x #[]) #[]
                for (p, ys) in (m0.outAdj[w]!).toList do
                  let need := (obls.filter (·.1 == p)).map (·.2)
                  for y in ys do
                    let missing := need.filter fun t => !(nodeClasses[y]!).contains t
                    if missing.isEmpty || nodeClasses.size ≥ maxNodes then
                      (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                        addEdge p u y edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
                    else
                      -- A private successor that also satisfies the universal obligations of u.
                      let mut ncy := nodeClasses[y]!
                      for t in missing do
                        ncy := ncy.insert t
                        for s in supMap.getD t #[] do
                          if s != thing && s != nothing then ncy := ncy.insert s
                      let fresh := nodeClasses.size
                      nodeClasses := nodeClasses.push ncy
                      outAdj := outAdj.push {}
                      inAdj := inAdj.push {}
                      for (q, zs) in (m0.outAdj[y]!).toList do
                        for z in zs do
                          (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                            addEdge q fresh (if z == y then fresh else z) edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
                      (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
                        addEdge p u fresh edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
              anyChanged := true
              edgesDirty := true

    if !anyChanged && outer > 0 then break

  let beforeFinalSelf := edgeSet.size
  for (c, p) in selfPairs do
    for u in [0:nodeClasses.size] do
      if (nodeClasses[u]!).contains c then
        (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
          addEdge p u u edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
  if edgesDirty || edgeSet.size != beforeFinalSelf then
    (edgeSet, roleEdgeCnt, cappedRoles, outAdj, inAdj, activeOut, activeIn) :=
      closeRBox edgeSet roleEdgeCnt cappedRoles outAdj inAdj activeOut activeIn
  return (buildSortedModel nodeClasses outAdj inAdj, wmap)

/-- Extract a kernel-verified countermodel summary from `m` against the ORIGINAL ontology `o`:
    1. When every axiom holds on `m`, verifies the full model via `checkCBCanonicalModel`.
    2. Otherwise, when `o` avoids `owl:topObjectProperty`/`owl:topDataProperty`, shrinks to the
       maximal clean sub-signature `fs` for the disjoint union `I_base ⊕ restrictToSig(m, fs)`
       (verified by `checkCBDisjointPartialModel`, keeping ABox assertions, `ObjectOneOf`,
       `ObjectHasValue`, `HasKey`, and datatype axioms intact at zero cost!).
    3. Otherwise, falls back to standalone ⊥-locality `checkCBPartialModel`. -/
def harvestVerifiedCBModel (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (namedClasses : List IRI) (namedClassSet : Std.HashSet IRI)
    (m : CBCanonicalModel) (witnessNode : Std.HashMap IRI Nat) (numWorkers : Nat) :
    List (IRI × List IRI) :=
  if m.numNodes == 0 || !checkAdjConsistent m numWorkers then []
  else
    let axOk := (mapListPar numWorkers (checkCBAxiom m) o).toArray
    if axOk.all id then
      -- Every axiom of `o` holds on `m`: verify full model via `checkCBCanonicalModel`
      if checkCBCanonicalModel o m numWorkers then
        Id.run do
          let mut out : Array (IRI × List IRI) := #[]
          for c in namedClasses do
            if c == thing then
              let cand := (m.nodeClasses.getD 0 {}).toList.filter fun b =>
                b != thing && b != nothing && namedClassSet.contains b
              out := out.push (thing, cand)
            else if c != nothing then
              let x? := match witnessNode[c]? with
                | some x => some x
                | none => (m.clsNodes.getD c #[])[0]?
              if let some x := x? then
                if x < m.numNodes && m.hasCls c x then
                  let witnesses := m.clsNodes.getD c #[]
                  let cand := (m.nodeClasses.getD x {}).toList.filter fun b =>
                    b != c && b != thing && b != nothing && namedClassSet.contains b &&
                      witnesses.all (m.hasCls b)
                  out := out.push (c, cand)
          return out.toList
      else []
    else
      let extractForSig (fs : ModuleExtraction.ModuleSig) : List (IRI × List IRI) := Id.run do
        let mut out : Array (IRI × List IRI) := #[]
        for c in namedClasses do
          if c == thing then
            let cand := (m.nodeClasses.getD 0 {}).toList.filter fun b =>
              b != thing && b != nothing && namedClassSet.contains b && fs.hasCls b
            out := out.push (thing, cand)
          else if c != nothing && fs.hasCls c then
            let x? := match witnessNode[c]? with
              | some x => some x
              | none => (m.clsNodes.getD c #[])[0]?
            if let some x := x? then
              if x < m.numNodes && m.hasCls c x then
                let cand := (m.nodeClasses.getD x {}).toList.filter fun b =>
                  b != thing && b != nothing && namedClassSet.contains b && fs.hasCls b
                out := out.push (c, cand)
        return out.toList
      if o.all axiomNoTopProp then
        match buildCBDisjointPartialSig idx axOk with
        | some fs =>
          if checkCBDisjointPartialModel o m fs numWorkers then extractForSig fs else []
        | none => []
      else
        match buildCBPartialSig idx axOk with
        | some fs =>
          if checkCBPartialModel o m fs numWorkers then extractForSig fs else []
        | none => []

private theorem harvestVerifiedCBModel_workers_eq (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (namedClasses : List IRI) (namedClassSet : Std.HashSet IRI)
    (m : CBCanonicalModel) (witnessNode : Std.HashMap IRI Nat) (w : Nat) :
    harvestVerifiedCBModel o idx namedClasses namedClassSet m witnessNode w =
      harvestVerifiedCBModel o idx namedClasses namedClassSet m witnessNode 1 := by
  simp only [harvestVerifiedCBModel, checkAdjConsistent_workers_eq, mapListPar_eq,
    checkCBCanonicalModel_workers_eq, checkCBDisjointPartialModel_workers_eq,
    checkCBPartialModel_workers_eq]

/-- Run Horn-$\mathcal{SHIQ}$ saturation, returning both:
    1. the kernel-verified positive subsumptions & unsatisfiable classes (`HornCBResult`), and
    2. kernel-verified countermodel summaries `List (IRI × List IRI)` verified against the
       ORIGINAL ontology `o` via `checkCBCanonicalModel` / `checkCBDisjointPartialModel` /
       `checkCBPartialModel`.
    On nearly-Horn ontologies with positive disjunctions (`owl:unionOf`), also builds two
    Horn-strengthened countermodels (picking left vs. right disjuncts) in parallel and
    verifies them directly against the original unmodified ontology `o`. -/
def runHornCBWithPartialModel (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (namedClasses : List IRI) (namedClassSet : Std.HashSet IRI) (numWorkers : Nat := 8)
    (maxContexts : Nat := 4096) (maxCtxSize : Nat := 10) (maxLinks : Nat := 32768) :
    HornCBResult × List (IRI × List IRI) :=
  let norm := extractHornSHIQ o
  let canPartial := o.all axiomNoTopProp || !hasUnsupportedAlwaysNonLocal idx
  let effMaxContexts := max maxContexts (norm.table.classes.size * 2)
  let effMaxLinks := max maxLinks (norm.table.classes.size * 16)
  let cert := saturateHornSHI norm effMaxContexts maxCtxSize effMaxLinks
  if checkCBSound norm cert numWorkers then
    let res : HornCBResult := {
      subs := extractNamedSubs norm cert
      unsats := extractNamedUnsats norm cert
      isPureHornSHIQ := norm.isPureHornSHIQ
      verified := true
    }
    if res.unsats.contains thing || !canPartial then
      (res, [])
    else
      let (mBase, wBase) := buildCBCanonicalModel o norm cert
      let sBase := harvestVerifiedCBModel o idx namedClasses namedClassSet mBase wBase numWorkers
      let hasPosUnion := !norm.isPureHornSHIQ && o.any axiomHasPosUnion
      let baseCov := (sBase.foldl (fun s (c, _) => s.insert c) ({} : Std.HashSet IRI)).size
      if baseCov * 2 ≥ namedClasses.length then
        if !hasPosUnion then
          (res, sBase)
        else
          -- Raw model already covers most classes: use fast dual Horn-strengthening for unions
          let runStr := fun (pickFirst : Bool) () =>
            let normS := extractHornSHIQ (strengthenOnt pickFirst o)
            let effC := max maxContexts (normS.table.classes.size * 2)
            let effL := max maxLinks (normS.table.classes.size * 16)
            let certS := saturateHornSHI normS effC maxCtxSize effL
            let (mS, wS) := buildCBCanonicalModel o normS certS
            harvestVerifiedCBModel o idx namedClasses namedClassSet mS wS (max 1 (numWorkers / 2))
          let (s1, s2) := runPar2 numWorkers (runStr true) (runStr false)
          (res, sBase ++ s1 ++ s2)
      else
        -- Raw model had low coverage (e.g. multi-way unions or qualified `min`/`exact` ≥ 2):
        -- run dual parallel post-pass repair.
        let (sRep1, sRep2) :=
          if o.length ≤ 80000 then
            runPar2 numWorkers
              (fun () =>
                let (m1, w1) := repairCBCanonicalModel o res.subs mBase wBase false
                harvestVerifiedCBModel o idx namedClasses namedClassSet m1 w1 (max 1 (numWorkers / 2)))
              (fun () =>
                let (m2, w2) := repairCBCanonicalModel o res.subs mBase wBase true
                harvestVerifiedCBModel o idx namedClasses namedClassSet m2 w2 (max 1 (numWorkers / 2)))
          else ([], [])
        let combined := sBase ++ sRep1 ++ sRep2
        let repCov := (combined.foldl (fun s (c, _) => s.insert c) ({} : Std.HashSet IRI)).size
        if repCov * 2 ≥ namedClasses.length || !hasPosUnion then
          (res, combined)
        else
          let runStr := fun (pickFirst : Bool) () =>
            let normS := extractHornSHIQ (strengthenOnt pickFirst o)
            let effC := max maxContexts (normS.table.classes.size * 2)
            let effL := max maxLinks (normS.table.classes.size * 16)
            let certS := saturateHornSHI normS effC maxCtxSize effL
            let (mS, wS) := buildCBCanonicalModel o normS certS
            harvestVerifiedCBModel o idx namedClasses namedClassSet mS wS (max 1 (numWorkers / 2))
          let (s1, s2) := runPar2 numWorkers (runStr true) (runStr false)
          (res, combined ++ s1 ++ s2)
  else
    ({ subs := [], unsats := [], isPureHornSHIQ := false, verified := false }, [])

theorem runHornCBWithPartialModel_workers_eq (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (namedClasses : List IRI) (namedClassSet : Std.HashSet IRI)
    (w maxContexts maxCtxSize maxLinks : Nat) :
    runHornCBWithPartialModel o idx namedClasses namedClassSet w maxContexts maxCtxSize maxLinks =
      runHornCBWithPartialModel o idx namedClasses namedClassSet 1 maxContexts maxCtxSize maxLinks := by
  simp only [runHornCBWithPartialModel, runPar2_eq, checkCBSound_workers_eq,
    harvestVerifiedCBModel_workers_eq]


end Sabrina.OWL2.HornCB
