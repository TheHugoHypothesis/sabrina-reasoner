import Sabrina.Kernel.RefutationCheck
import Sabrina.Kernel.LocalModelCheck

/-! # E-HYP: DL-Clause Representation and Clausification over `CoreTBox` IDs

    Untrusted HermiT-style DL-clause compiler operating strictly on `CoreTBox p` integer
    concept/role IDs (`Nat`), avoiding all `String` hashing in the hot loop.

    Every compiled clause retains its exact `ClauseOrigin` (`tboxIdx`, `lhs`, `rhs`, etc.) so that
    refutation search (`Search.lean`) emits a kernel-checkable `IntRefute` certificate directly,
    and open blocked completion graphs extract to `LocalGraph` for `checkLocalModel`.
-/

namespace Sabrina.OWL2.Hypertableau

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Coupled

/-! ### 1. DL-Clause & Origin Metadata -/

/-- Source of a compiled DL-clause, used to reconstruct `IntRefute` proof steps on clash. -/
inductive ClauseOrigin where
  /-- TBox axiom `c.tbox[tboxIdx] = (lhs, rhs)` absorbed as `bodyConcepts ⊑ headDisj`. -/
  | tbox (tboxIdx : Nat) (lhs rhs : Nat)
  /-- Disjunction node `j = l ⊔ r` flattened into n-ary head disjuncts. -/
  | disjNode (j : Nat)
  /-- Universal elimination `(∀ρ.f)(x) ∧ ρ(x, y) → f(y)`. -/
  | allNode (j ρ f : Nat)
  /-- Nominal equivalence `j(x) ∧ j(y) → x ≈ y`. -/
  | nomMerge (j : Nat)
  deriving Repr, Inhabited

/-- A unary-bodied DL-clause `⋀ bodyConcepts(x) → ⋁ headDisj(x)` (empty `headDisj` = `⊥`).
    When `bodyConcepts.size > 1`, `watchA` and `watchB` index the first two body concepts so
    hyperresolution wakes only when one of the watched triggers is asserted on a node. -/
structure DLClause where
  id : Nat
  bodyConcepts : Array Nat
  headDisj : Array Nat
  watchA : Nat
  watchB : Nat
  origin : ClauseOrigin
  deriving Inhabited

/-- Precomputed read-only DL-clause base and flat `Nat`-indexed metadata over `CoreTBox p`. -/
structure ClauseBase where
  numConcepts : Nat
  numRoles : Nat
  topId? : Option Nat
  botId? : Option Nat
  isTop : Array Bool
  isBot : Array Bool
  isNom : Array Bool
  isDataId : Array Bool
  conjInfo : Array (Option (Nat × Nat))
  disjInfo : Array (Option (Nat × Nat))
  someInfo : Array (Option (Nat × Nat))
  minInfo : Array (Option (Nat × Nat × Nat))
  allInfo : Array (Option (Nat × Nat))
  maxInfo : Array (Option (Nat × Nat × Nat))
  selfInfo : Array (Option Nat)
  negSelfInfo : Array (Option Nat)
  selfConceptsByRole : Array (Array Nat)
  dualOf : Array (Option Nat)
  /-- Strictly directed `c.table.lookup (c.concept k).dual` for `IntRefute.choose`. -/
  dualForward : Array (Option Nat)
  superRoles : Array (Array Nat)
  inverseRole : Array Nat
  chains : Array InternedChain
  chainsByRole : Array (Array Nat)
  irreflexive : Array (Option Nat)
  asymmetric : Array (Option Nat)
  disjointRoles : Array (Array (Nat × Nat))
  reflexive : Array (Nat × Nat)
  clauses : Array DLClause
  /-- For each concept id `k`, indices into `clauses` watching `k` (includes unit-body clauses). -/
  watchByConcept : Array (Array Nat)
  /-- For each concept id `k`, indices into `clauses` with `k` as the single body concept
      and a single head concept (fast Horn propagation). -/
  unitHornByConcept : Array (Array Nat)
  /-- For each concept id `k`, all `conjId` where `k` is a conjunct of `conjId` (antecedent-only). -/
  conjByMember : Array (Array (Nat × Nat × Nat)) -- k ↦ #[(other, conjId, 0=k is left / 1=k is right)]
  /-- For each concept id `k`, all `disjId` where `k` is a disjunct of `disjId` (antecedent-only). -/
  disjByArg : Array (Array (Nat × Bool))           -- k ↦ #[(disjId, isRight)]
  /-- Unsupported TBox entries `(lhs, rhs, supLeaves, unsupPairs)`:
      already refuted for free on node `u` whenever any `k ∈ supLeaves` is absent from `u`
      (matching `conjRefutedLocalD` in `CertCtx.lean:22-24`). -/
  unsupClauses : Array (Nat × Nat × Array Nat × Array (Nat × Nat))
  /-- Class assertions indexed by nominal concept ID. -/
  classAssByNom : Array (Array (Nat × Nat))        -- nomId ↦ #[(conceptId, idx)]
  /-- Object assertions indexed by source nominal concept ID. -/
  objAssByNom : Array (Array (Nat × Nat × Nat))    -- srcNom ↦ #[(roleId, tgtNom, idx)]
  /-- Same-individual assertions indexed by nominal concept ID. -/
  sameIndByNom : Array (Array (Nat × Nat))         -- nomId ↦ #[(otherNom, idx)]
  /-- Different-individual assertions indexed by nominal concept ID. -/
  diffIndByNom : Array (Array (Nat × Nat))         -- nomId ↦ #[(otherNom, idx)]
  /-- Negative object assertions indexed by role ID. -/
  negObjByRole : Array (Array (Nat × Nat × Nat))   -- roleId ↦ #[(srcNom, tgtNom, idx)]
  /-- Data assertions indexed by nominal concept ID: `(dataId, idx, isNeg)`. -/
  dataAssByNom : Array (Array (Nat × Nat × Bool))
  /-- All concept IDs `d` that appear as the filler of some `≤cnt ρ.d` constraint. -/
  maxFillersOfRole : Array (Array (Nat × Nat × Nat)) -- roleId ↦ #[(maxConceptId, cnt, fillerId)]
  /-- All concept IDs `c` that appear as `∀ρ.c` triggered by role `ρ`. -/
  allFillersOfRole : Array (Array (Nat × Nat))     -- roleId ↦ #[(allConceptId, fillerId)]
  /-- Role-body hyperresolution triggers: every antecedent `∃ρ.f` / `≥1 ρ.f` compiled as
      `ρ(u, w) ∧ f(w) → (∃ρ.f)(u)` (plus optional direct `tboxIdx` when top-level LHS). -/
  existTriggersByRole : Array (Array (Nat × Nat × Option (Nat × Nat))) -- ρ ↦ #[(fillerId, existId, some (rhsId, tboxIdx))]
  /-- Whether `k` participates in any disjunctive clause head or `.disj` node. -/
  isDisjunctive : Array Bool
  /-- Global O(1) short-circuit flags for Horn / cardinality-free ontologies. -/
  hasDisjNodes : Bool := false
  hasDisjClauses : Bool := false
  hasMaxNodes : Bool := false
  /-- True iff chain `ci` can ever trigger an `allElim`, `existIntro`, role-char clash, or another useful chain. -/
  chainUseful : Array Bool := #[]
  /-- True iff `c.table` contains at least one datatype restriction concept. -/
  hasDataConcepts : Bool := false
  /-- Precomputed `dataImpliesStep` targets: `j ↦ #[k]` where `dataLower(j)` implies `k ∈ dataAnte`. -/
  dataImpliesEdges : Array (Array Nat) := #[]
  /-- Check node data labels `js` via `solveDataCSP`:
      returns `none` on an exact `clashData` unsat CSP, or `some unrefuted` listing any `dataAnte`
      IDs not yet in `uLab` that `dataOk` still requires deciding. -/
  checkDataNode : Array Nat → Std.HashSet Nat → Option (Array Nat) := fun _ _ => some #[]
  deriving Inhabited

/-! ### 2. Concept Helpers & Compilation -/

private def isDataConcept : Concept → Bool
  | .dataSome .. | .dataAll .. | .dataMin .. | .dataMax .. | .dataValue .. => true
  | _ => false

private def pushTo (arr : Array (Array α)) (idx : Nat) (x : α) : Array (Array α) :=
  if idx < arr.size then arr.modify idx (·.push x) else arr

private def dedupNat (xs : Array Nat) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Nat := #[]
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out

/-- Flatten nested `.conj` nodes into leaf conjunct IDs. -/
private partial def flattenConj (nodes : Array Node) (k : Nat) (acc : Array Nat) : Array Nat :=
  match nodes[k]? with
  | some (.conj l r) => flattenConj nodes r (flattenConj nodes l acc)
  | _ => acc.push k

/-- Flatten nested `.disj` nodes into leaf disjunct IDs. -/
private partial def flattenDisj (nodes : Array Node) (k : Nat) (acc : Array Nat) : Array Nat :=
  match nodes[k]? with
  | some (.disj l r) => flattenDisj nodes r (flattenDisj nodes l acc)
  | _ => acc.push k

/-- Compute a concept's exact negation ID if already interned in `t.ids`. -/
private def lookupDual (t : Table) (k : Nat) : Option Nat :=
  match t.concepts[k]? with
  | some con => t.lookup con.dual
  | none => none

/-- Compile `CoreTBox p` and `CoreTBox.Index` into a flat `ClauseBase`. -/
def compileClauseBase (c : CoreTBox p) (ix : CoreTBox.Index) : ClauseBase := Id.run do
  let t := c.table
  let nC := t.nodes.size
  let nR := t.roles.size
  let topId? := t.lookup .top
  let botId? := t.lookup .bottom

  let mut isTop := Array.replicate nC false
  let mut isBot := Array.replicate nC false
  let mut isNom := Array.replicate nC false
  let mut isDataId := Array.replicate nC false
  let mut conjInfo : Array (Option (Nat × Nat)) := Array.replicate nC none
  let mut disjInfo : Array (Option (Nat × Nat)) := Array.replicate nC none
  let mut someInfo : Array (Option (Nat × Nat)) := Array.replicate nC none
  let mut minInfo : Array (Option (Nat × Nat × Nat)) := Array.replicate nC none
  let mut allInfo : Array (Option (Nat × Nat)) := Array.replicate nC none
  let mut maxInfo : Array (Option (Nat × Nat × Nat)) := Array.replicate nC none
  let mut selfInfo : Array (Option Nat) := Array.replicate nC none
  let mut negSelfInfo : Array (Option Nat) := Array.replicate nC none
  let mut selfConceptsByRole : Array (Array Nat) := Array.replicate nR #[]
  let mut dualOf : Array (Option Nat) := Array.replicate nC none
  let mut dualForward : Array (Option Nat) := Array.replicate nC none
  let mut conjByMember : Array (Array (Nat × Nat × Nat)) := Array.replicate nC #[]
  let mut disjByArg : Array (Array (Nat × Bool)) := Array.replicate nC #[]
  let mut maxFillersOfRole : Array (Array (Nat × Nat × Nat)) := Array.replicate nR #[]
  let mut allFillersOfRole : Array (Array (Nat × Nat)) := Array.replicate nR #[]
  let mut isDisjunctive := Array.replicate nC false

  -- Collect the subconcepts of TBox antecedents, also below `∃ρ` (as `dataAntecedents` does), so
  -- `conjIntro`, `disjIntro`, `existIntro` and the data choices cover all that `checkLocalModel` needs.
  let mut anteSet : Std.HashSet Nat := {}
  let mut anteWork : Array Nat := #[]
  for (lhs, _) in c.tbox do
    if !anteSet.contains lhs then
      anteSet := anteSet.insert lhs
      anteWork := anteWork.push lhs
  let mut awi := 0
  while awi < anteWork.size do
    let k := anteWork[awi]!
    awi := awi + 1
    match t.nodes[k]? with
    | some (.conj l r) | some (.disj l r) =>
      if !anteSet.contains l then anteSet := anteSet.insert l; anteWork := anteWork.push l
      if !anteSet.contains r then anteSet := anteSet.insert r; anteWork := anteWork.push r
    | some (.some _ f) | some (.min 1 _ f) =>
      if !anteSet.contains f then anteSet := anteSet.insert f; anteWork := anteWork.push f
    | _ => pure ()

  for k in [0:nC] do
    match lookupDual t k with
    | some d =>
      dualForward := dualForward.set! k (some d)
      dualOf := dualOf.set! k (some d)
      if d < nC && (dualOf.getD d none).isNone then
        dualOf := dualOf.set! d (some k)
    | none => pure ()
    match t.concepts[k]? with
    | some con => isDataId := isDataId.set! k (isDataConcept con)
    | none => pure ()
    match t.nodes[k]? with
    | some .top => isTop := isTop.set! k true
    | some .bottom => isBot := isBot.set! k true
    | some (.conj l r) =>
      conjInfo := conjInfo.set! k (some (l, r))
      if anteSet.contains k then
        conjByMember := pushTo conjByMember l (r, k, 0)
        conjByMember := pushTo conjByMember r (l, k, 1)
    | some (.disj l r) =>
      disjInfo := disjInfo.set! k (some (l, r))
      isDisjunctive := isDisjunctive.set! k true
      if anteSet.contains k then
        disjByArg := pushTo disjByArg l (k, false)
        disjByArg := pushTo disjByArg r (k, true)
    | some (.some ρ f) => someInfo := someInfo.set! k (some (ρ, f))
    | some (.min cnt ρ f) => minInfo := minInfo.set! k (some (cnt, ρ, f))
    | some (.all ρ f) =>
      allInfo := allInfo.set! k (some (ρ, f))
      allFillersOfRole := pushTo allFillersOfRole ρ (k, f)
    | some (.max cnt ρ f) =>
      maxInfo := maxInfo.set! k (some (cnt, ρ, f))
      maxFillersOfRole := pushTo maxFillersOfRole ρ (k, cnt, f)
    | some (.atom (.nom _ true)) => isNom := isNom.set! k true
    | some (.atom (.self r true)) =>
      match t.lookupRole r with
      | some ρ =>
        selfInfo := selfInfo.set! k (some ρ)
        selfConceptsByRole := pushTo selfConceptsByRole ρ k
      | none => pure ()
    | some (.atom (.self r false)) =>
      match t.lookupRole r with
      | some ρ => negSelfInfo := negSelfInfo.set! k (some ρ)
      | none => pure ()
    | _ => pure ()

  -- Role metadata
  let mut chainsByRole : Array (Array Nat) := Array.replicate nR #[]
  for ci in [0:c.chains.size] do
    let ch := c.chains[ci]!
    let mut seenR : Std.HashSet Nat := {}
    for ρ in ch.body do
      if !seenR.contains ρ then
        seenR := seenR.insert ρ
        chainsByRole := pushTo chainsByRole ρ ci

  let mut irreflexive : Array (Option Nat) := Array.replicate nR none
  for i in [0:c.irreflexive.size] do
    let ρ := c.irreflexive[i]!
    if ρ < nR then irreflexive := irreflexive.set! ρ (some i)

  let mut asymmetric : Array (Option Nat) := Array.replicate nR none
  for i in [0:c.asymmetric.size] do
    let ρ := c.asymmetric[i]!
    if ρ < nR then asymmetric := asymmetric.set! ρ (some i)

  let mut disjointRoles : Array (Array (Nat × Nat)) := Array.replicate nR #[]
  for i in [0:c.disjoint.size] do
    let (r1, r2) := c.disjoint[i]!
    disjointRoles := pushTo disjointRoles r1 (r2, i)
    disjointRoles := pushTo disjointRoles r2 (r1, i)

  let mut reflexive : Array (Nat × Nat) := #[]
  for i in [0:c.reflexive.size] do
    reflexive := reflexive.push (c.reflexive[i]!, i)

  -- ABox indices keyed by nominal concept ID
  let mut classAssByNom : Array (Array (Nat × Nat)) := Array.replicate nC #[]
  for i in [0:c.classAssertions.size] do
    let (ja, jc) := c.classAssertions[i]!
    classAssByNom := pushTo classAssByNom ja (jc, i)

  let mut objAssByNom : Array (Array (Nat × Nat × Nat)) := Array.replicate nC #[]
  for i in [0:c.objAssertions.size] do
    let (ρ, ja, jb) := c.objAssertions[i]!
    objAssByNom := pushTo objAssByNom ja (ρ, jb, i)

  let mut sameIndByNom : Array (Array (Nat × Nat)) := Array.replicate nC #[]
  for i in [0:c.sameInds.size] do
    let (ja, jb) := c.sameInds[i]!
    -- `IntRefute.aboxSame` checks `b.hasLabel u ja` and adds `jb`, so index only by `ja`.
    sameIndByNom := pushTo sameIndByNom ja (jb, i)

  let mut diffIndByNom : Array (Array (Nat × Nat)) := Array.replicate nC #[]
  for i in [0:c.diffInds.size] do
    let (ja, jb) := c.diffInds[i]!
    diffIndByNom := pushTo diffIndByNom ja (jb, i)
    diffIndByNom := pushTo diffIndByNom jb (ja, i)

  let mut negObjByRole : Array (Array (Nat × Nat × Nat)) := Array.replicate nR #[]
  for i in [0:c.negObjAssertions.size] do
    let (ρ, ja, jb) := c.negObjAssertions[i]!
    negObjByRole := pushTo negObjByRole ρ (ja, jb, i)

  let mut dataAssByNom : Array (Array (Nat × Nat × Bool)) := Array.replicate nC #[]
  for i in [0:c.dataAssertions.size] do
    let (ja, jd) := c.dataAssertions[i]!
    dataAssByNom := pushTo dataAssByNom ja (jd, i, false)
  for i in [0:c.negDataAssertions.size] do
    let (ja, jd) := c.negDataAssertions[i]!
    dataAssByNom := pushTo dataAssByNom ja (jd, i, true)

  -- Clausify TBox axioms with body flattening, head flattening, and tautology elimination.
  let mut clauses : Array DLClause := #[]
  let mut freq : Array Nat := Array.replicate nC 0
  let mut rawClauses : Array (Array Nat × Array Nat × ClauseOrigin) := #[]
  let mut existTriggersByRole : Array (Array (Nat × Nat × Option (Nat × Nat))) := Array.replicate nR #[]
  let mut existIndexed : Std.HashSet Nat := {}

  for ti in [0:c.tbox.size] do
    let (lhs, rhs) := c.tbox[ti]!
    -- HermiT/Konclude role-body trigger: `∃ρ.f ⊑ rhs` (or `≥1 ρ.f ⊑ rhs`) fires deterministically
    -- whenever `ρ(u, w)` and `f(w)` hold, emitting `existIntro` + `told` with zero branching.
    match t.nodes[lhs]? with
    | some (.some ρ f) | some (.min 1 ρ f) =>
      existTriggersByRole := pushTo existTriggersByRole ρ (f, lhs, some (rhs, ti))
      existIndexed := existIndexed.insert lhs
    | _ => pure ()

  -- Also index every `.some ρ f` / `.min 1 ρ f` appearing inside conjunctive/disjunctive TBox
  -- antecedents so `existIntro` + `conjIntro` fire and `checkLocalModel.checkExistFast` passes.
  for k in anteWork do
    if !existIndexed.contains k then
      match t.nodes[k]? with
      | some (.some ρ f) | some (.min 1 ρ f) =>
        existTriggersByRole := pushTo existTriggersByRole ρ (f, k, none)
        existIndexed := existIndexed.insert k
      | _ => pure ()

  for ti in [0:c.tbox.size] do
    let (lhs, rhs) := c.tbox[ti]!
    let body := dedupNat (flattenConj t.nodes lhs #[])
    let head := dedupNat (flattenDisj t.nodes rhs #[])
    let bodyHasBot := body.any (fun k => isBot.getD k false)
    let headHasTop := head.any (fun k => isTop.getD k false)
    let taut := body.any (fun k => head.contains k)
    if !bodyHasBot && !headHasTop && !taut then
      -- Strip redundant `⊤` conjuncts from multi-conjunct bodies, but KEEP `[topId]` for `⊤ ⊑ rhs`
      -- GCIs so they fire on every node via `addTop`!
      let bodyNoTop := body.filter (fun k => !(isTop.getD k false))
      let body' := if bodyNoTop.isEmpty then body else bodyNoTop
      let head' := head.filter (fun k => !(isBot.getD k false))
      if !body'.isEmpty then
        for k in body' do
          if k < nC then freq := freq.modify k (· + 1)
        rawClauses := rawClauses.push (body', head', .tbox ti lhs rhs)

  -- Also install watch triggers keyed by the rarest body concepts (binary absorption).
  let mut watchByConcept : Array (Array Nat) := Array.replicate nC #[]
  let mut unitHornByConcept : Array (Array Nat) := Array.replicate nC #[]

  for (body, head, origin) in rawClauses do
    let cid := clauses.size
    -- Choose the two rarest concepts in one O(|body|) pass (no list allocation or sorting).
    let mut bestA := body[0]!
    let mut freqA := freq.getD bestA 0
    let mut bestB := bestA
    let mut freqB := freqA
    if body.size ≥ 2 then
      let b1 := body[1]!
      let f1 := freq.getD b1 0
      if f1 < freqA then
        bestB := bestA; freqB := freqA
        bestA := b1; freqA := f1
      else
        bestB := b1; freqB := f1
      for idx in [2:body.size] do
        let x := body[idx]!
        let fx := freq.getD x 0
        if fx < freqA then
          bestB := bestA; freqB := freqA
          bestA := x; freqA := fx
        else if fx < freqB then
          bestB := x; freqB := fx
    let _ := freqB
    let cl : DLClause := {
      id := cid
      bodyConcepts := body
      headDisj := head
      watchA := bestA
      watchB := bestB
      origin := origin
    }
    clauses := clauses.push cl
    if body.size == 1 && head.size == 1 then
      unitHornByConcept := pushTo unitHornByConcept bestA cid
    else
      -- Watch every body concept for hyperresolution completeness when backtracking/merging
      -- changes node labels; for large conjunctions this still fires only when ALL body
      -- concepts are present, avoiding all speculative branching.
      watchByConcept := pushTo watchByConcept bestA cid
      if body.size ≥ 2 then
        for k in body do
          if k != bestA then
            watchByConcept := pushTo watchByConcept k cid

  -- Identify unsupported TBox axioms (matching `LocalCertCtx.unsupTBox` / `conjRefutedLocalD`
  -- 100% via `isUnsupportedAntecedent`), including recursive `∃r.¬A`, `dataAll`/`dataMax`, etc.
  let isSupportedLeaf := fun (k : Nat) =>
    !isUnsupportedAntecedent t (k + 1) k
  let mut unsupClauses : Array (Nat × Nat × Array Nat × Array (Nat × Nat)) := #[]
  for (lhs, rhs) in c.tbox do
    if isUnsupportedAntecedent t (lhs + 1) lhs then
      let leaves := dedupNat (flattenConj t.nodes lhs #[])
      let mut supLeaves : Array Nat := #[]
      let mut unsupPairs : Array (Nat × Nat) := #[]
      for k in leaves do
        if isSupportedLeaf k then
          supLeaves := supLeaves.push k
        else
          match dualOf.getD k none with
          | some dk => unsupPairs := unsupPairs.push (k, dk)
          | none => pure ()
      unsupClauses := unsupClauses.push (lhs, rhs, supLeaves, unsupPairs)

  let hasDisjNodes := disjInfo.any Option.isSome
  let hasDisjClauses := clauses.any fun cl => cl.headDisj.size ≥ 2
  let hasMaxNodes := maxInfo.any Option.isSome

  -- Compute `chainUseful[ci]` via fixpoint: a chain `body → head` is useful iff `head` (or any
  -- super-role / inverse thereof) participates in `allFillersOfRole`, `existTriggersByRole`,
  -- a role characteristic, or the body of another useful chain.
  let roleHasDirectUse := fun (r0 : Nat) =>
    (ix.superRoles.getD r0 #[]).any fun r =>
      let invR := ix.inverse.getD r r
      !(allFillersOfRole.getD r #[]).isEmpty ||
      !(allFillersOfRole.getD invR #[]).isEmpty ||
      !(existTriggersByRole.getD r #[]).isEmpty ||
      !(existTriggersByRole.getD invR #[]).isEmpty ||
      (irreflexive.getD r none).isSome ||
      (asymmetric.getD r none).isSome ||
      !(disjointRoles.getD r #[]).isEmpty ||
      !(negObjByRole.getD r #[]).isEmpty
  let mut chainUseful : Array Bool := c.chains.map fun ch => roleHasDirectUse ch.head
  let mut chChanged := true
  while chChanged do
    chChanged := false
    for ci in [0:c.chains.size] do
      if !chainUseful[ci]! then
        let h := c.chains[ci]!.head
        let feedsUseful := (ix.superRoles.getD h #[]).any fun r =>
          let invR := ix.inverse.getD r r
          (chainsByRole.getD r #[]).any (fun ci2 => chainUseful.getD ci2 false) ||
          (chainsByRole.getD invR #[]).any (fun ci2 => chainUseful.getD ci2 false)
        if feedsUseful then
          chainUseful := chainUseful.set! ci true
          chChanged := true

  let hasDataConcepts := isDataId.any id
  let dataAnte : Array Nat := Id.run do
    let mut out : Array Nat := #[]
    if hasDataConcepts then
      for k in anteWork do
        -- As for the checker: `unsupClauses` has the negative forms, and no solution would ever refute them here.
        if k < t.concepts.size && isPosDataConcept (c.concept k) then
          out := out.push k
    return out
  let mut dataImpliesEdges : Array (Array Nat) := Array.replicate nC #[]
  if hasDataConcepts && !dataAnte.isEmpty then
    for j in [0:min nC t.concepts.size] do
      if isDataId.getD j false then
        if let some low := dataLower (c.concept j) then
          for k in dataAnte do
            if k != j && dataImplies p low (c.concept k) == some true then
              dataImpliesEdges := pushTo dataImpliesEdges j k
  let checkDataNode : Array Nat → Std.HashSet Nat → Option (Array Nat) :=
    if !hasDataConcepts then fun _ _ => some #[]
    else fun js uLab =>
      if js.isEmpty then some #[]
      else
        let ds := js.toList.map c.concept
        let csp := mkSubjectsDataCSP p [(0, ds)] []
        if !csp.isSROIQD then some #[]
        else match solveDataCSP csp with
          | none => none
          | some sol =>
            let unref := dataAnte.filter fun k =>
              !uLab.contains k && !Verification.dataSolRefutes (c.concept k) sol &&
              !(ds.all fun d => match dataLower d with
                | none => true
                | some low => dataImplies p low (c.concept k) == some false)
            some unref

  return {
    numConcepts := nC
    numRoles := nR
    topId?
    botId?
    isTop
    isBot
    isNom
    isDataId
    conjInfo
    disjInfo
    someInfo
    minInfo
    allInfo
    maxInfo
    selfInfo
    negSelfInfo
    selfConceptsByRole
    dualOf
    dualForward
    superRoles := ix.superRoles
    inverseRole := ix.inverse
    chains := c.chains
    chainsByRole
    irreflexive
    asymmetric
    disjointRoles
    reflexive
    clauses
    watchByConcept
    unitHornByConcept
    conjByMember
    disjByArg
    unsupClauses
    classAssByNom
    objAssByNom
    sameIndByNom
    diffIndByNom
    negObjByRole
    dataAssByNom
    maxFillersOfRole
    allFillersOfRole
    existTriggersByRole
    isDisjunctive
    hasDisjNodes
    hasDisjClauses
    hasMaxNodes
    chainUseful
    hasDataConcepts
    dataImpliesEdges
    checkDataNode
  }

end Sabrina.OWL2.Hypertableau
