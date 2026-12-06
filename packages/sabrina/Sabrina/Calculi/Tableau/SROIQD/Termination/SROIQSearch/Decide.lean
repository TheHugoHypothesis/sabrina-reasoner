import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQSearch.Rules

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (PathRegex Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedForest

private local instance : Hashable Concept := ⟨hashConcept⟩
private local instance : LawfulHashable Concept := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩
private local instance : Hashable Guard := ⟨fun g => mixHash g.state.hashCode (hashConcept g.filler)⟩
private local instance : LawfulHashable Guard := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

/-! ### Full fair `sroiqStep` sweep -/

private def sroiqSweep {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (s : SROIQState rank p)
    (rootResult : {r // r = solveDataCSP (s.forest.rootDataCSP p)}) (forced : ForcedTBoxIndex p)
    (triggers : TriggerIndex p) (languages : RoleLanguageLookup rank p) (adv : GuardAdvance)
    (labels : ExactLabelIndex s.forest) (guards : GuardIndex s.forest) (unblocked : UnblockedIndex s.forest)
    (edges : Thunk {es // es = storedEdges s.forest}) (skip : Nat → List Concept → OrientedRole → Concept → Bool) :
    Inspection rank p s ((∀ d ls r c, skip d ls r c = false) →
      s.forest.reblock.BlockedClashFree p ∧ s.forest.reblock.BlockedSaturated rank p) :=
  let all :=
    (((((((((((inspectClash hsroiqd s rootResult labels unblocked edges.get).andThen fun _ => inspectNomPos s unblocked).andThen
      fun _ => inspectKeyCls s).andThen
      fun _ => inspectKeyObjSplit s).andThen
      fun _ => inspectKeyMerge s).andThen
      fun _ => inspectLabels hsroiqd s languages labels guards unblocked).andThen
      fun _ => inspectTBox s forced triggers labels unblocked).andThen
      fun _ => inspectRules s edges.get).andThen
      fun _ => inspectReflexive s).andThen
      fun _ => inspectGuardSteps s edges.get adv guards).andThen
      fun _ => inspectGuardAccept s).andThen
      fun _ => (inspectNN s unblocked).andThen fun _ =>
        (inspectUpperBounds s unblocked).andThen fun _ =>
          (inspectWitnesses s unblocked skip).andThen fun _ => inspectMaxQual s labels unblocked
  all.mapDone fun ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcf, hnomPos⟩, hkeyCls⟩, hkeyObj⟩, hkeyMerge⟩,
      ⟨hconj, hdisj, hguardStart, hselfPos⟩⟩, htbox⟩, hrules⟩, hrefl⟩, hguardStep⟩, hguardAcc⟩,
      ⟨hnn, hmaxBound, ⟨hsome, hmin⟩, hmaxQual⟩⟩ => fun hskip =>
    have hbv : s.forest.reblock.BlockingValid := reblock_valid s.forest
    have hrootUnb : ∀ x y, s.forest.isRoot x = true →
        (s.forest.isRoot y = true ∨ s.forest.Child x y) → s.forest.reblock.Unblocked y := by
      intro x y hxr h
      rcases h with hyr | hch
      · exact root_unblocked hbv hyr
      · exact child_of_root_unblocked hbv hxr hch
    ⟨hcf, {
      blocking := hbv
      bindings := reblock_bindings s.bindings
      root := s.abox.root
      classAssertions := s.abox.classAssertions
      objAssertions := s.abox.objAssertions
      negObjAssertions := s.abox.negObjAssertions
      sameInds := fun ab hm r₁ r₂ h1 h2 =>
        hnomPos r₁ (root_unblocked hbv h1.isRoot) ab.2 r₂ (s.abox.sameInds ab hm r₁ h1) h2
      diffInds := s.abox.diffInds
      dataAssertions := s.abox.dataAssertions
      negDataAssertions := s.abox.negDataAssertions
      nomPos := hnomPos
      conj := hconj
      disj := hdisj
      some := fun x hux r c hm => by
        rcases hsome x hux r c hm with hsk | ⟨y, hy1, hy2, hy3⟩
        · rw [hskip _ _ r c] at hsk; cases hsk
        exact ⟨y, fun hxr => hrootUnb x y hxr (hy1 hxr), hy2, hy3⟩
      min := fun x hux n r c hm => by
        obtain ⟨ws, hlen, hnd, hsp⟩ := hmin x hux n r c hm
        exact ⟨ws, hlen, hnd, fun y hy =>
          ⟨fun hxr => hrootUnb x y hxr ((hsp y hy).1 hxr), (hsp y hy).2.1, (hsp y hy).2.2⟩⟩
      maxQual := hmaxQual
      nnEliminated := hnn
      maxBound := hmaxBound
      selfPos := hselfPos
      tbox := htbox
      rules := hrules
      reflexive := hrefl
      guardStart := hguardStart
      guardStep := hguardStep
      guardAccept := hguardAcc
      keyCls := hkeyCls
      keyObjSplit := hkeyObj
      keyMerge := hkeyMerge }⟩

/-! ### Batched deterministic labels -/

/-- A label every model-realization of the state forces at node `x`. -/
private structure ForcedLabel (rank : Rank) (p : Problem) (s : SROIQState rank p) where
  x : s.forest.Node
  c : Concept
  hc : c ∈ sroiqClos p
  hno : c ∉ s.forest.labels x
  sound : ∀ i : Interpretation datatypeMap, p.Models i → ∀ env,
    s.forest.Realizes i env → holds i (env x) c

private def stateAddLabels {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (items : List (s.forest.Node × Concept)) (hall : ∀ it ∈ items, it.2 ∈ sroiqClos p) :
    SROIQState rank p where
  forest := s.forest.addLabels items
  within := addLabels_within s.within hall
  bindings := ⟨s.bindings.nomComplete, s.bindings.anonComplete, s.bindings.nomFunctional,
    s.bindings.anonFunctional⟩
  geom := addLabels_geom s.geom items
  abox := addLabels_aboxSeeded s.abox items
  nomsSound := s.nomsSound

/-- Add every collected forced label in one transition. -/
private def batchLabelStep {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (head : ForcedLabel rank p s) (rest : List (ForcedLabel rank p s)) : ExplainedStep rank p s :=
  let all := head :: rest
  let pairs := all.map fun it => (it.x, it.c)
  have hall : ∀ it ∈ pairs, it.2 ∈ sroiqClos p := by
    intro it hit
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hit
    exact f.hc
  let next := stateAddLabels s pairs hall
  { branches := [next]
    sound := fun i hm env hr => ⟨next, List.mem_cons_self .., env,
      addLabels_realizes hr fun it hit => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hit
        exact f.sound i hm env hr⟩
    strict := fun _ hn => by
      obtain rfl := List.mem_singleton.mp hn
      exact .addLabels pairs hall head.x head.c
        (List.mem_map.mpr ⟨head, List.mem_cons_self .., rfl⟩) head.hno rfl }

/-- Forced labels: guard-accept fillers at any node, plus conjunction parts and consequents of
    triggered TBox inclusions at unblocked nodes. Each carries its own soundness proof. -/
private def collectForcedLabels {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (triggers : TriggerIndex p) (labels : ExactLabelIndex s.forest)
    (unblocked : UnblockedIndex s.forest) : List (ForcedLabel rank p s) := Id.run do
  let b := s.forest
  let mut out : Array (ForcedLabel rank p s) := #[]
  let mut seen : Std.HashSet (Nat × Concept) := {}
  -- Newest nodes first: new forced items almost always sit there, and any
  -- non-empty batch is a valid step, so stop after a small window once found.
  let mut scanned := 0
  for x in (List.finRange (b.size + 1)).reverse do
    if out.size > 0 && scanned ≥ 16 then break
    scanned := scanned + 1
    for ⟨g, hg⟩ in (b.guardLabels x).attach do
      if hnull : g.state.nullable = true then
        if hf : labels.val x g.filler then pure () else
          if !seen.contains (x.val, g.filler) then
            seen := seen.insert (x.val, g.filler)
            out := out.push {
              x := x, c := g.filler
              hc := sroiq_guard_filler_mem (s.within.guards x hg)
              hno := fun hm => hf (labels.contains_iff.mpr hm)
              sound := fun i _ env hr => guard_accept_sound (hr.guards x g hg) hnull }
    -- Blocked nodes are scanned too: a forced item is sound and strict at any node,
    -- and skipping them would force a full blocking recomputation every step.
    if true then
      for ⟨d, hd⟩ in (b.labels x).attach do
        match d, hd with
        | .conj a c, hd =>
          if ha : labels.val x a then pure () else
            if !seen.contains (x.val, a) then
              seen := seen.insert (x.val, a)
              out := out.push {
                x := x, c := a
                hc := sroiqClos_operands (s.within.labels x hd) (by simp [operands])
                hno := fun hm => ha (labels.contains_iff.mpr hm)
                sound := fun i _ env hr => (hr.labels x _ hd).1 }
          if hc : labels.val x c then pure () else
            if !seen.contains (x.val, c) then
              seen := seen.insert (x.val, c)
              out := out.push {
                x := x, c := c
                hc := sroiqClos_operands (s.within.labels x hd) (by simp [operands])
                hno := fun hm => hc (labels.contains_iff.mpr hm)
                sound := fun i _ env hr => (hr.labels x _ hd).2 }
        | _, _ => pure ()
      let atoms := (b.labels x).filterMap litTrue?
      let cands := triggers.untriggered ++ atoms.flatMap fun a => triggers.buckets.getD a []
      for ⟨q, hq⟩ in cands do
        if hsup : labels.val x q.sup then pure () else
          if lazySkips labels x q then pure () else
            match q.sub.triggeringPremises (labels.val x) with
            | some support =>
              if !seen.contains (x.val, q.sup) then
                seen := seen.insert (x.val, q.sup)
                out := out.push {
                  x := x, c := q.sup
                  hc := (tbox_mem_sroiqClos hq).2
                  hno := fun hm => hsup (labels.contains_iff.mpr hm)
                  sound := fun i hm env hr => hm.tbox q hq (env x) (support.property.2 i (env x)
                    fun d hd => hr.labels x d (labels.contains_iff.mp (support.property.1 d hd))) }
            | none => pure ()
  return out.toList

private structure ForcedGuard (rank : Rank) (p : Problem) (s : SROIQState rank p) where
  x : s.forest.Node
  g : Guard
  hg : g ∈ sroiqGuards rank p
  hno : g ∉ s.forest.guardLabels x
  sound : ∀ i : Interpretation datatypeMap, p.Models i → ∀ env,
    s.forest.Realizes i env → g.Holds i (env x)

private def stateAddGuards {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (items : List (s.forest.Node × Guard)) (hall : ∀ it ∈ items, it.2 ∈ sroiqGuards rank p) :
    SROIQState rank p where
  forest := s.forest.addGuards items
  within := addGuards_within s.within hall
  bindings := ⟨s.bindings.nomComplete, s.bindings.anonComplete, s.bindings.nomFunctional,
    s.bindings.anonFunctional⟩
  geom := addGuards_geom s.geom items
  abox := ⟨s.abox.root, s.abox.classAssertions, s.abox.objAssertions, s.abox.negObjAssertions,
    s.abox.sameInds, s.abox.diffInds, s.abox.dataAssertions, s.abox.negDataAssertions⟩
  nomsSound := s.nomsSound

/-- Add every collected forced guard in one transition. -/
private def batchGuardStep {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (head : ForcedGuard rank p s) (rest : List (ForcedGuard rank p s)) : ExplainedStep rank p s :=
  let all := head :: rest
  let pairs := all.map fun it => (it.x, it.g)
  have hall : ∀ it ∈ pairs, it.2 ∈ sroiqGuards rank p := by
    intro it hit
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hit
    exact f.hg
  let next := stateAddGuards s pairs hall
  { branches := [next]
    sound := fun i hm env hr => ⟨next, List.mem_cons_self .., env,
      addGuards_realizes hr fun it hit => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hit
        exact f.sound i hm env hr⟩
    strict := fun _ hn => by
      obtain rfl := List.mem_singleton.mp hn
      exact .addGuards pairs hall head.x head.g
        (List.mem_map.mpr ⟨head, List.mem_cons_self .., rfl⟩) head.hno rfl }

/-- Forced guards: initial guards for `∀ r. c` at unblocked nodes and guard transitions along
    stored edges. Each carries its own soundness proof. -/
private def collectForcedGuards {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (s : SROIQState rank p) (unblocked : UnblockedIndex s.forest)
    (languages : RoleLanguageLookup rank p) (adv : GuardAdvance) (guards : GuardIndex s.forest)
    (edges : {es // es = storedEdges s.forest}) :
    List (ForcedGuard rank p s) := Id.run do
  let b := s.forest
  let mut out : Array (ForcedGuard rank p s) := #[]
  let mut addedByNode : Array (Array Guard) := Array.replicate (b.size + 1) #[]
  -- Newest nodes first: new forced items almost always sit there, and any
  -- non-empty batch is a valid step, so stop after a small window once found.
  let mut scanned := 0
  for x in (List.finRange (b.size + 1)).reverse do
    if out.size > 0 && scanned ≥ 16 then break
    scanned := scanned + 1
    -- Blocked nodes are scanned too: a forced item is sound and strict at any node,
    -- and skipping them would force a full blocking recomputation every step.
    if true then
      for ⟨d, hd⟩ in (b.labels x).attach do
        match d, hd with
        | .all r c, hd =>
          let g : Guard := ⟨languages.val r, c⟩
          have hgEq : g = ⟨roleLanguage rank p r, c⟩ :=
            congrArg (fun lookup => (⟨lookup r, c⟩ : Guard)) languages.property
          if hg : guards.val x g then pure () else
            if !(addedByNode[x.val]!).contains g then
              addedByNode := addedByNode.modify x.val (·.push g)
              out := out.push {
                x := x, g := g
                hg := hgEq.symm ▸ sroiq_initial_guard_mem (s.within.labels x hd)
                hno := fun hm => hg (guards.contains_iff.mpr hm)
                sound := fun _ hm _ hr =>
                  hgEq.symm ▸ initial_guard_sound (p.sroiqdInput hsroiqd).regular hm
                    (hr.labels x (.all r c) hd) }
        | _, _ => pure ()
  if out.size > 0 then return out.toList
  for ⟨(x, y, r), he⟩ in edges.val.attach do
    for ⟨g, hg⟩ in (b.guardLabels x).attach do
      for ⟨k, hk'⟩ in (adv.val g r).attach do
        have hk : k ∈ g.advance r := adv.property ▸ hk'
        if hky : guards.val y k then pure () else
          if !(addedByNode[y.val]!).contains k then
            addedByNode := addedByNode.modify y.val (·.push k)
            out := out.push {
              x := y, g := k
              hg := sroiq_guards_closed (s.within.guards x hg) r hk
              hno := fun hm => hky (guards.contains_iff.mpr hm)
              sound := fun _ _ _ hr =>
                guard_step_sound (hr.guards x g hg)
                  (hr.edges r x y (mem_storedEdges.mp (edges.property ▸ he))) hk }
  return out.toList

private def sroiqStepWith {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (s : SROIQState rank p)
    (rootResult : {r // r = solveDataCSP (s.forest.rootDataCSP p)}) (forced : ForcedTBoxIndex p)
    (triggers : TriggerIndex p) (languages : RoleLanguageLookup rank p) (adv : GuardAdvance)
    (skip : Nat → List Concept → OrientedRole → Concept → Bool) :
    Option (ExplainedStep rank p s) :=
  -- Apply every currently forced label, or else every forced guard, in one transition.
  -- The full sweep runs only when nothing is forced; the indexes are built once per step.
  let labels := buildExactLabelIndex s.forest
  let guards := buildGuardIndex s.forest
  let unblocked := buildUnblockedIndex s.forest
  let edges : Thunk {es // es = storedEdges s.forest} :=
    Thunk.mk fun _ => ⟨storedEdges s.forest, rfl⟩
  match countingClash? s forced with
  | some clash => some clash
  | none =>
    match collectForcedLabels s triggers labels unblocked with
    | head :: rest => some (batchLabelStep s head rest)
    | [] =>
      match collectForcedGuards hsroiqd s unblocked languages adv guards edges.get with
      | head :: rest => some (batchGuardStep s head rest)
      | [] =>
        match sroiqSweep hsroiqd s rootResult forced triggers languages adv labels guards unblocked edges skip with
        | .step t => some t
        | .done _ => none

/-- Single fair search step for full `SROIQ(D)`: returns `none` iff the reblocked
forest is clash-free and fully saturated; otherwise emits a sound, strictly
progressing branching transition. -/
def sroiqStepCached {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (skip : Nat → List Concept → OrientedRole → Concept → Bool) (s : SROIQState rank p) : Option (SROIQCheckedStep rank p s) :=
  (sroiqStepWith hsroiqd s ⟨solveDataCSP (s.forest.rootDataCSP p), rfl⟩ (buildForcedTBoxIndex p)
    (buildTriggerIndex p)
    ⟨roleLanguage rank p, rfl⟩ ⟨Guard.advance, rfl⟩ skip).map
    (·.toSROIQCheckedStep)

def sroiqStep {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (s : SROIQState rank p) : Option (SROIQCheckedStep rank p s) :=
  sroiqStepCached hsroiqd (fun _ _ _ _ => false) s

private theorem sroiqStepWith_eq {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (s : SROIQState rank p) (result : {r // r = solveDataCSP (s.forest.rootDataCSP p)})
    (forced : {f // f = buildForcedTBoxIndex p}) (triggers : {t // t = buildTriggerIndex p})
    (languages : RoleLanguageLookup rank p) (adv : GuardAdvance)
    (skip : Nat → List Concept → OrientedRole → Concept → Bool) :
    (sroiqStepWith hsroiqd s result forced.val triggers.val languages adv skip).map
      (·.toSROIQCheckedStep) =
      sroiqStepCached hsroiqd skip s := by
  obtain ⟨_, rfl⟩ := forced
  obtain ⟨_, rfl⟩ := triggers
  have hLanguage : languages = ⟨roleLanguage rank p, rfl⟩ := Subtype.ext languages.property
  have hAdv : adv = ⟨Guard.advance, rfl⟩ := Subtype.ext adv.property
  unfold sroiqStepCached
  rw [hLanguage, hAdv, show result = ⟨solveDataCSP (s.forest.rootDataCSP p), rfl⟩ from
    Subtype.ext result.property]

theorem sroiqStep_fair {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    {s : SROIQState rank p} (h : sroiqStep hsroiqd s = none) :
    s.forest.reblock.BlockedClashFree p ∧ s.forest.reblock.BlockedSaturated rank p := by
  unfold sroiqStep sroiqStepCached sroiqStepWith at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hd _
          exact hd (fun _ _ _ _ => rfl)

/-! ### Search relation, refutations, verdicts, and fuel-free `decideSROIQDAccessible` -/

inductive SROIQFollows {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true) :
    SROIQState rank p → SROIQState rank p → Prop where
  | child {s next : SROIQState rank p} {t : SROIQCheckedStep rank p s}
      (hstep : sroiqStep hsroiqd s = some t) (hmem : next ∈ t.branches) :
      SROIQFollows hsroiqd next s

theorem SROIQFollows.strictStep {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    {next s : SROIQState rank p} (h : SROIQFollows hsroiqd next s) :
    SROIQStrictStep rank p s.forest next.forest := by
  cases h with
  | child _ hmem => exact ‹SROIQCheckedStep rank p s›.strict next hmem

structure SROIQOpenLeaf (rank : Rank) (p : Problem) where
  forest : BlockedForest
  clashFree : forest.BlockedClashFree p
  saturated : forest.BlockedSaturated rank p

inductive SROIQRefutation {rank : Rank} {p : Problem} : SROIQState rank p → Prop where
  | step {s : SROIQState rank p} (t : SROIQCheckedStep rank p s)
      (closed : ∀ next ∈ t.branches, SROIQRefutation next) : SROIQRefutation s

theorem SROIQRefutation.sound {rank : Rank} {p : Problem} {s : SROIQState rank p}
    (ref : SROIQRefutation s) : ¬ s.forest.Sat p := by
  induction ref with
  | step t _ ih =>
    rintro ⟨i, hm, env, hreal⟩
    obtain ⟨next, hmem, env', hnext⟩ := t.sound i hm env hreal
    exact ih next hmem ⟨i, hm, env', hnext⟩

inductive SROIQVerdict {rank : Rank} {p : Problem} (s : SROIQState rank p) where
  | sat (leaf : SROIQOpenLeaf rank p)
  | unsat (ref : SROIQRefutation s)

private structure RootDataMemo where
  problem : DataCSP
  result : Option (List DataEdge)
  correct : result = solveDataCSP problem

private def solveRootData (problem : DataCSP) (memo : Option RootDataMemo) :
    {entry : RootDataMemo // entry.problem = problem} :=
  match memo with
  | none => ⟨⟨problem, solveDataCSP problem, rfl⟩, rfl⟩
  | some previous =>
    if h : previous.problem = problem then ⟨previous, h⟩
    else ⟨⟨problem, solveDataCSP problem, rfl⟩, rfl⟩

private def refreshLookups (forest : BlockedForest) : BlockedForest := forest

private def snapshotLookup {n : Nat} {α : Type} (get : Fin n → α) :
    { lookup : Fin n → α // lookup = get } :=
  let table := Vector.ofFn get
  ⟨fun x => table[x.val], funext fun x => Vector.getElem_ofFn x.isLt⟩

private theorem snapshotLookup_eq {n : Nat} {α : Type} (get : Fin n → α) :
    snapshotLookup get = ⟨get, rfl⟩ :=
  Subtype.ext (snapshotLookup get).property

private def refreshLookupsIndexed (forest : BlockedForest) : BlockedForest :=
  let isRoot := snapshotLookup forest.isRoot
  let nomLevel := snapshotLookup forest.nomLevel
  let parent := snapshotLookup forest.parent
  let labels := snapshotLookup forest.labels
  let guardLabels := snapshotLookup forest.guardLabels
  let down := snapshotLookup forest.down
  let up := snapshotLookup forest.up
  let loops := snapshotLookup forest.loops
  let toRoot := snapshotLookup forest.toRoot
  let blockedBy := snapshotLookup forest.blockedBy
  { forest with
    isRoot := isRoot.val
    nomLevel := nomLevel.val
    parent := parent.val
    labels := labels.val
    guardLabels := guardLabels.val
    down := down.val
    up := up.val
    loops := loops.val
    toRoot := toRoot.val
    blockedBy := blockedBy.val
    root0 := by simpa only [isRoot.property] using forest.root0
    parent_lt := by simpa only [isRoot.property, parent.property] using forest.parent_lt
    rootEdges_valid := by simpa only [isRoot.property] using forest.rootEdges_valid
    toRoot_valid := by simpa only [isRoot.property, parent.property, toRoot.property] using forest.toRoot_valid
    noms_valid := by simpa only [isRoot.property] using forest.noms_valid
    anons_valid := by simpa only [isRoot.property] using forest.anons_valid
    nnBounds_valid := by simpa only [isRoot.property, nomLevel.property] using forest.nnBounds_valid
    keyDisjoint_valid := by simpa only [isRoot.property] using forest.keyDisjoint_valid }

@[csimp] private theorem refreshLookups_eq_indexed : refreshLookups = refreshLookupsIndexed := by
  funext forest
  simp only [refreshLookups, refreshLookupsIndexed, snapshotLookup_eq]

-- Bound closure lookup depth while amortizing snapshot construction across steps.
private def refreshState {rank : Rank} {p : Problem} (state : SROIQState rank p)
    (depth : Nat) : SROIQState rank p :=
  if depth % 1 = 0 then { state with forest := refreshLookups state.forest } else state

private theorem refreshState_eq {rank : Rank} {p : Problem} (state : SROIQState rank p)
    (depth : Nat) : refreshState state depth = state := by
  unfold refreshState
  split
  · cases state; rfl
  · rfl

private inductive BranchCheck {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (xs : List (SROIQState rank p)) where
  | sat (leaf : SROIQOpenLeaf rank p)
  | jump (clash : { _c : NodeClash p // ∀ (i : Interpretation datatypeMap), p.Models i →
      ∀ env, ¬ s.forest.Realizes i env })
  | closed (proof : ∀ next ∈ xs, SROIQRefutation next) (clashes : List (Option (NodeClash p)))

private def checkBranches {rank : Rank} {p : Problem} {s : SROIQState rank p}
    (t : SROIQCheckedStep rank p s)
    (visit : ∀ next ∈ t.branches, List (NodeClash p) →
      SROIQVerdict next × Option (NodeClash p) × List (NodeClash p)) :
    (xs : List (SROIQState rank p)) → (∀ next ∈ xs, next ∈ t.branches) → List (NodeClash p) →
      BranchCheck s xs × List (NodeClash p)
  | [], _, cache => (.closed (fun _ h => (List.not_mem_nil h).elim) [], cache)
  | x :: xs, hsub, cache =>
    match visit x (hsub x (List.mem_cons_self ..)) cache with
    | (.sat leaf, _, cache') => (.sat leaf, cache')
    | (.unsat ref, clash, cache') =>
      let cache' := match clash with
        | some c => (c :: cache').take 32
        | none => cache'
      if let some jump := clash.bind s.forest.checkNodeClash then
        (.jump jump, cache')
      else
        match checkBranches t visit xs (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) cache' with
        | (.sat leaf, c) => (.sat leaf, c)
        | (.jump jump, c) => (.jump jump, c)
        | (.closed rest clashes, c) =>
          (.closed (fun y hy =>
            match List.mem_cons.mp hy with
            | .inl h => h ▸ ref
            | .inr h => rest y h) (clash :: clashes), c)

-- The problem-level indexes are parameters so they are built once per decision,
-- not once per search step.
@[noinline] private def decideSROIQDAccessibleWith {rank : Rank} {p : Problem}
    (hsroiqd : p.isSROIQD rank = true)
    (forced : {f // f = buildForcedTBoxIndex p}) (triggers : {t // t = buildTriggerIndex p})
    (languages : RoleLanguageLookup rank p) (adv : GuardAdvance)
    {s : SROIQState rank p} (acc : Acc (SROIQFollows hsroiqd) s) : SROIQVerdict s := by
  let A := { state : SROIQState rank p // Acc (SROIQFollows hsroiqd) state }
  let less : A → A → Prop := InvImage (SROIQFollows hsroiqd) Subtype.val
  let wf : WellFounded less := ⟨fun a => InvImage.accessible Subtype.val a.property⟩
  let run (state : A)
      (visit : ∀ next, less next state → Option RootDataMemo → Nat → List (NodeClash p) →
        SROIQVerdict next.val × Option (NodeClash p) × List (NodeClash p))
      (memo : Option RootDataMemo) (depth : Nat) (cache : List (NodeClash p)) :
      SROIQVerdict state.val × Option (NodeClash p) × List (NodeClash p) :=
    let current := refreshState state.val depth
    have hcurrent : current = state.val := refreshState_eq state.val depth
    -- A label set refuted earlier in this decision closes any state where it reappears.
    match cache.findSome? current.forest.checkClashAnywhere with
    | some clash =>
      let closed := (closeStep (s := current) clash.property).toSROIQCheckedStep
      (.unsat (hcurrent ▸ .step closed fun _ h => nomatch h), some clash.val, cache)
    | none =>
    let problem := current.forest.rootDataCSP p
    let saved := solveRootData problem memo
    let result : {r // r = solveDataCSP problem} :=
      ⟨saved.val.result, saved.val.correct.trans (congrArg solveDataCSP saved.property)⟩
    match h : sroiqStepWith hsroiqd current result forced.val triggers.val languages adv (fun _ _ _ _ => false) with

    | none =>
      let complete := sroiqStep_fair ((sroiqStepWith_eq hsroiqd current result forced triggers languages adv (fun _ _ _ _ => false)).symm.trans
        (congrArg (Option.map (·.toSROIQCheckedStep)) h))
      (.sat ⟨current.forest.reblock, complete.1, complete.2⟩, none, cache)
    | some t =>
      let step := t.toSROIQCheckedStep
      match checkBranches step
        (fun next hn c =>
          have hstep := (sroiqStepWith_eq hsroiqd current result forced triggers languages adv (fun _ _ _ _ => false)).symm.trans
            (congrArg (Option.map (·.toSROIQCheckedStep)) h)
          have smaller : SROIQFollows hsroiqd next state.val :=
            hcurrent ▸ SROIQFollows.child hstep hn
          visit ⟨next, state.property.inv smaller⟩ smaller
            (some saved.val) (depth + 1) c)
        t.branches (fun _ h => h) cache with
      | (.sat leaf, c) => (.sat leaf, none, c)
      | (.jump clash, c) =>
        let closed := (closeStep (s := current) clash.property).toSROIQCheckedStep
        (.unsat (hcurrent ▸ .step closed fun _ h => nomatch h), some clash.val, c)
      | (.closed proof clashes, c) =>
        let expl := t.clash <|> (t.localRule.bind (·.resolve clashes))
        let c := match expl with
          | some e => (e :: c).take 32
          | none => c
        (.unsat (hcurrent ▸ .step step proof), expl, c)
  exact (wf.fix run ⟨s, acc⟩ none 1 []).1

/-- Fuel-free decision procedure for any accessible `SROIQ(D)` search state. -/
def decideSROIQDAccessible {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    {s : SROIQState rank p} (acc : Acc (SROIQFollows hsroiqd) s) : SROIQVerdict s :=
  decideSROIQDAccessibleWith hsroiqd ⟨buildForcedTBoxIndex p, rfl⟩ ⟨buildTriggerIndex p, rfl⟩
    (buildRoleLanguageLookup rank p) (buildGuardAdvance rank p (buildRoleLanguageLookup rank p)) acc

theorem decideSROIQDAccessible_sat_iff {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    (a : Acc (SROIQFollows hsroiqd) (SROIQState.initial rank p)) :
    (∃ leaf, decideSROIQDAccessible hsroiqd a = .sat leaf) ↔ p.Sat := by
  cases h : decideSROIQDAccessible hsroiqd a with
  | sat leaf =>
    exact ⟨fun _ => sroiqd_blocked_saturated_sat hsroiqd leaf.clashFree leaf.saturated, fun _ => ⟨leaf, rfl⟩⟩
  | unsat ref =>
    exact ⟨by rintro ⟨_, h⟩; contradiction,
      fun hp => (ref.sound ((SROIQState.initial_sat_iff rank p).mpr hp)).elim⟩

theorem decideSROIQDAccessible_unsat_iff {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    (a : Acc (SROIQFollows hsroiqd) (SROIQState.initial rank p)) :
    (∃ ref, decideSROIQDAccessible hsroiqd a = .unsat ref) ↔ ¬ p.Sat := by
  cases h : decideSROIQDAccessible hsroiqd a with
  | sat leaf =>
    exact ⟨by rintro ⟨_, h⟩; contradiction,
      fun h => (h (sroiqd_blocked_saturated_sat hsroiqd leaf.clashFree leaf.saturated)).elim⟩
  | unsat ref =>
    exact ⟨fun _ hp => ref.sound ((SROIQState.initial_sat_iff rank p).mpr hp), fun _ => ⟨ref, rfl⟩⟩

theorem decideSROIQDAccessible_ontology_iff {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    (a : Acc (SROIQFollows hsroiqd) (SROIQState.initial rank p))
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top) :
    ((∃ leaf, decideSROIQDAccessible hsroiqd a = .sat leaf) ↔ Satisfiable datatypeMap o) ∧
    ((∃ ref, decideSROIQDAccessible hsroiqd a = .unsat ref) ↔ ¬ Satisfiable datatypeMap o) := by
  have spec := (Normalize.normalizeWithDefs_sat_iff hnorm).trans (satisfiable_iff_sat p hroot)
  exact ⟨(decideSROIQDAccessible_sat_iff a).trans spec.symm,
    (decideSROIQDAccessible_unsat_iff a).trans (not_congr spec.symm)⟩

def decideSROIQAccessible {rank : Rank} {p : Problem} (hsroiq : p.isSROIQ rank = true)
    {s : SROIQState rank p}
    (acc : Acc (SROIQFollows (p.isSROIQ_implies_isSROIQD hsroiq)) s) : SROIQVerdict s :=
  decideSROIQDAccessible (p.isSROIQ_implies_isSROIQD hsroiq) acc

theorem decideSROIQAccessible_sat_iff {rank : Rank} {p : Problem} {hsroiq : p.isSROIQ rank = true}
    (a : Acc (SROIQFollows (p.isSROIQ_implies_isSROIQD hsroiq)) (SROIQState.initial rank p)) :
    (∃ leaf, decideSROIQAccessible hsroiq a = .sat leaf) ↔ p.Sat :=
  decideSROIQDAccessible_sat_iff a

theorem decideSROIQAccessible_unsat_iff {rank : Rank} {p : Problem} {hsroiq : p.isSROIQ rank = true}
    (a : Acc (SROIQFollows (p.isSROIQ_implies_isSROIQD hsroiq)) (SROIQState.initial rank p)) :
    (∃ ref, decideSROIQAccessible hsroiq a = .unsat ref) ↔ ¬ p.Sat :=
  decideSROIQDAccessible_unsat_iff a

theorem decideSROIQAccessible_ontology_iff {rank : Rank} {o : Ontology} {defs : Normalize.DatatypeDefs}
    {p : Problem} {hsroiq : p.isSROIQ rank = true}
    (a : Acc (SROIQFollows (p.isSROIQ_implies_isSROIQD hsroiq)) (SROIQState.initial rank p))
    (hnorm : Normalize.normalizeWithDefs o = some (defs, p)) (hroot : p.root = .top) :
    ((∃ leaf, decideSROIQAccessible hsroiq a = .sat leaf) ↔ Satisfiable datatypeMap o) ∧
    ((∃ ref, decideSROIQAccessible hsroiq a = .unsat ref) ↔ ¬ Satisfiable datatypeMap o) :=
  decideSROIQDAccessible_ontology_iff a hnorm hroot

/-! ### Cached search: skipped witnesses, proof-carrying refutations -/

/-- One step of the cached search relation. -/
def CachedFollows {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (skip : Nat → List Concept → OrientedRole → Concept → Bool) (next s : SROIQState rank p) : Prop :=
  ∃ t, sroiqStepCached hsroiqd skip s = some t ∧ next ∈ t.branches

theorem CachedFollows.strictStep {rank : Rank} {p : Problem} {hsroiqd : p.isSROIQD rank = true}
    {skip : Nat → List Concept → OrientedRole → Concept → Bool} {next s : SROIQState rank p} (h : CachedFollows hsroiqd skip next s) :
    SROIQStrictStep rank p s.forest next.forest := by
  obtain ⟨t, _, hm⟩ := h
  exact t.strict next hm

/-- A cached search either refutes the state with a proof built from sound steps, or stops
    at an open forest. An open forest may rely on skipped witnesses, so it only proposes
    a model, which the caller must check. -/
inductive CachedVerdict {rank : Rank} {p : Problem} (s : SROIQState rank p) where
  | unsat (ref : SROIQRefutation s)
  | opened (forest : BlockedForest)
  /-- The step budget ran out before a verdict. -/
  | exhausted

/-- Verdicts of the branches of one cached step. A refuted branch whose clash explanation
    already holds in the parent refutes the parent directly (backjumping), as in the exact
    search. -/
private inductive CachedBranches {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (xs : List (SROIQState rank p)) where
  | stopped (forest : Option BlockedForest)
  | jump (clash : { _c : NodeClash p // ∀ (i : Interpretation datatypeMap), p.Models i →
      ∀ env, ¬ s.forest.Realizes i env })
  | closed (refs : ∀ x ∈ xs, SROIQRefutation x) (clashes : List (Option (NodeClash p)))

/-- Unsatisfiable label sets found so far in one search, newest first. -/
private abbrev ClashCache (p : Problem) := List (NodeClash p)

private def ClashCache.add {p : Problem} (cache : ClashCache p) : Option (NodeClash p) → ClashCache p
  | some c => (c :: cache).take 32
  | none => cache

private def collectBranchVerdicts {rank : Rank} {p : Problem} (s : SROIQState rank p) :
    (xs : List (SROIQState rank p)) →
      (∀ x ∈ xs, Nat → ClashCache p → CachedVerdict x × Nat × Option (NodeClash p) × ClashCache p) →
      Nat → ClashCache p → CachedBranches s xs × Nat × ClashCache p
  | [], _, fuel, cache => (.closed (fun _ h => (List.not_mem_nil h).elim) [], fuel, cache)
  | x :: rest, v, fuel, cache =>
    match v x (List.mem_cons_self ..) fuel cache with
    | (.opened f, fuel', _, cache') => (.stopped (some f), fuel', cache')
    | (.exhausted, fuel', _, cache') => (.stopped none, fuel', cache')
    | (.unsat ref, fuel', clash, cache') =>
      let cache' := cache'.add clash
      if let some jump := clash.bind s.forest.checkNodeClash then (.jump jump, fuel', cache') else
      match collectBranchVerdicts s rest (fun y hy => v y (List.mem_cons_of_mem _ hy)) fuel' cache' with
      | (.stopped f, fuel'', c) => (.stopped f, fuel'', c)
      | (.jump jump, fuel'', c) => (.jump jump, fuel'', c)
      | (.closed refs clashes, fuel'', c) => (.closed (fun y hy =>
        match List.mem_cons.mp hy with
        | .inl h => h ▸ ref
        | .inr h => refs y h) (clash :: clashes), fuel'', c)

/-- A cached unsatisfiable label set present at some node of `s`. -/
private def cachedClash {rank : Rank} {p : Problem} (s : SROIQState rank p) (cache : ClashCache p) :
    Option { _c : NodeClash p // ∀ (i : Interpretation datatypeMap), p.Models i →
      ∀ env, ¬ s.forest.Realizes i env } :=
  cache.findSome? s.forest.checkClashAnywhere

/-- Cached search from `s` with at most `fuel` steps over the whole search tree. The
    problem-level indexes are built once. Refuted branches report a clash explanation, so a
    conflict that does not depend on the latest choice closes the parent without visiting
    its remaining branches. Explanations are also kept in an unsatisfiability cache: a
    state where some node holds a cached label set closes at once. -/
def decideCachedWith {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (skip : Nat → List Concept → OrientedRole → Concept → Bool) (wf : WellFounded (CachedFollows hsroiqd skip))
    (fuel : Nat) (s : SROIQState rank p) : CachedVerdict s :=
  let forced : {f // f = buildForcedTBoxIndex p} := ⟨buildForcedTBoxIndex p, rfl⟩
  let triggers : {t // t = buildTriggerIndex p} := ⟨buildTriggerIndex p, rfl⟩
  let languages := buildRoleLanguageLookup rank p
  let adv := buildGuardAdvance rank p languages
  (wf.fix (C := fun s => Nat → Nat → ClashCache p →
      CachedVerdict s × Nat × Option (NodeClash p) × ClashCache p)
      (fun state visit fuel depth cache =>
    match fuel with
    | 0 => (.exhausted, 0, none, cache)
    | fuel + 1 =>
    -- Use the same equality-checked snapshots as exact search. Generations and merges can
    -- otherwise leave long lookup chains even when the live forest has only a few nodes.
    let current := refreshState state depth
    have hcurrent : current = state := refreshState_eq state depth
    match cachedClash current cache with
    | some clash =>
      let closed := (closeStep (s := current) clash.property).toSROIQCheckedStep
      (.unsat (hcurrent ▸ .step closed fun _ h => nomatch h), fuel, some clash.val, cache)
    | none =>
    let result : {r // r = solveDataCSP (current.forest.rootDataCSP p)} :=
      ⟨solveDataCSP (current.forest.rootDataCSP p), rfl⟩
    match h : sroiqStepWith hsroiqd current result forced.val triggers.val languages adv skip with
    | none => (.opened current.forest.reblock, fuel, none, cache)
    | some t =>
      let step := t.toSROIQCheckedStep
      have hstep : sroiqStepCached hsroiqd skip current = some step :=
        (sroiqStepWith_eq hsroiqd current result forced triggers languages adv skip).symm.trans
          (congrArg (Option.map (·.toSROIQCheckedStep)) h)
      match collectBranchVerdicts current step.branches
          (fun next hn rest c => visit next (hcurrent ▸ ⟨step, hstep, hn⟩) rest (depth + 1) c)
          fuel cache with
      | (.stopped (some f), fuel', c) => (.opened f, fuel', none, c)
      | (.stopped none, fuel', c) => (.exhausted, fuel', none, c)
      | (.jump clash, fuel', c) =>
        let closed := (closeStep (s := current) clash.property).toSROIQCheckedStep
        (.unsat (hcurrent ▸ .step closed fun _ h => nomatch h), fuel', some clash.val, c)
      | (.closed refs clashes, fuel', c) =>
        let expl := t.clash <|> (t.localRule.bind (·.resolve clashes))
        (.unsat (hcurrent ▸ .step step refs), fuel', expl, c.add expl))
    s fuel 1 []).1

#print axioms refreshLookups_eq_indexed
#print axioms inspectList_eq_shared
#print axioms sroiqStep_fair
#print axioms SROIQFollows.strictStep
#print axioms decideSROIQDAccessible_sat_iff
#print axioms decideSROIQDAccessible_unsat_iff
#print axioms decideSROIQDAccessible_ontology_iff


end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
