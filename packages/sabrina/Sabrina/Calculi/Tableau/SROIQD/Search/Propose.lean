import Sabrina.Calculi.Tableau.SROIQD.Search.CanonicalModel
import Sabrina.Observability.Trace
import Proofs.Calculi.Tableau.SROIQD.Branch
import Proofs.Calculi.Tableau.SROIQD.Model
import Proofs.Semantics.SROIQD.Semantics

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole InclusionVerdict)
open Sabrina.RoleChains (Graph)
open Sabrina.OWL2.Datatypes (Value FloatVal DateTimeVal datatypeMap decodeLiteral samplePattern)
open Sabrina.OWL2.DataRanges (compile compileSolvedRange SolvedRange)

local instance instHashableDataRange_Propose : Hashable DataRange := ⟨hashDataRange⟩

local instance instHashableConcept_Propose : Hashable Concept := ⟨hashConcept⟩

local instance instLawfulHashableDataRange_Propose : LawfulHashable DataRange := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

local instance instLawfulHashableConcept_Propose : LawfulHashable Concept := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

structure Limits where
  worlds : Nat := 16
  depth : Nat := 256
  visits : Nat := 20000

/-- Convert the default allowance for additional live worlds into the absolute
    cap used by search and certificate replay. Initialization assigns a world
    to the query root and to each named and anonymous individual; scale
    witness/depth/visit budgets proportionally so larger ABoxes do not stall
    before existential witnesses on named individuals are allocated. -/
def Limits.forProblem (p : Problem) (extra : Limits := {}) : Limits :=
  let nInds := 1 + p.nominals.length + p.anons.length
  { worlds := nInds + max extra.worlds (nInds * 2 + 64)
    depth := max extra.depth (nInds * 4 + 512)
    visits := max extra.visits (nInds * 16 + 20000) }

inductive Evidence where
  | model (model : SROIQDModel)
  /-- A closed search of the given depth; `succFirst` is the rule order to replay it with. -/
  | refutation (depth : Nat) (succFirst : Bool)

def Evidence.isModel : Evidence → Bool
  | .model _ => true
  | .refutation _ _ => false

def checkClosed (p : Problem) (maxNodes : Nat) : Nat → Branch → Bool
  | 0, _ => false
  | depth + 1, s =>
    match next p s maxNodes with
    | none => false
    | some t => t.branches.all (checkClosed p maxNodes depth)

private def provedClash {p : Problem} (s : Branch) (clash : NodeClash p) :
    Option { _c : NodeClash p // ¬ s.Sat p } :=
  if h : clash.premises.all (s.known clash.node) then
    some ⟨clash, fun ⟨i, hm, env, hs⟩ =>
      clash.sound i hm (env clash.node) fun c hc =>
        Branch.known_sound hs (List.all_eq_true.mp h c hc)⟩
  else none

private def explainLocalLabel (p : Problem) (st : StaticIndex p) (s : Branch) (x : Nat) (c : Concept) :
    Option (LocalLabelRule p) :=
  (s.labels.findSome? fun (y, label) =>
    if x != y then none
    else match label with
    | .conj a b =>
      (collectConjLeaves (.conj a b)).findSome? fun ⟨d, hd⟩ =>
        if h : c = d then
          some (.unary x [.conj a b] c fun i _ z hp =>
            h.symm ▸ hd i z (hp (.conj a b) (by simp)))
        else none
    | .disj a b =>
      if h : c = b ∧ s.known x a.dual = true then
        some (.unary x [.disj a b, a.dual] c fun i _ z hp => h.1.symm ▸
          (hp (.disj a b) (by simp)).resolve_left ((holds_dual i z a).mp (hp a.dual (by simp))))
      else if h : c = a ∧ s.known x b.dual = true then
        some (.unary x [.disj a b, b.dual] c fun i _ z hp => h.1.symm ▸
          (hp (.disj a b) (by simp)).resolve_right ((holds_dual i z b).mp (hp b.dual (by simp))))
      else if hcb : c = b then
        match haLit : a with
        | .lit clsA true =>
          (st.disjMap.getD clsA []).findSome? fun ⟨(other, q), hq⟩ =>
            if s.known x (.lit other true) then
              if hsup : q.sup = .bottom then
                if hsub1 : q.sub = .conj (.lit clsA true) (.lit other true) then
                  some (.unary x [.disj a b, .lit other true] c fun i hm z hp => by
                    rw [hcb]
                    refine (hp (.disj a b) (by simp)).resolve_left fun ha => ?_
                    rw [haLit] at ha
                    have hbot := hm.tbox q hq z (hsub1 ▸ ⟨ha, hp (.lit other true) (by simp)⟩)
                    rw [hsup] at hbot; exact hbot)
                else if hsub2 : q.sub = .conj (.lit other true) (.lit clsA true) then
                  some (.unary x [.disj a b, .lit other true] c fun i hm z hp => by
                    rw [hcb]
                    refine (hp (.disj a b) (by simp)).resolve_left fun ha => ?_
                    rw [haLit] at ha
                    have hbot := hm.tbox q hq z (hsub2 ▸ ⟨hp (.lit other true) (by simp), ha⟩)
                    rw [hsup] at hbot; exact hbot)
                else none
              else none
            else none
        | _ => none
      else if hca : c = a then
        match hbLit : b with
        | .lit clsB true =>
          (st.disjMap.getD clsB []).findSome? fun ⟨(other, q), hq⟩ =>
            if s.known x (.lit other true) then
              if hsup : q.sup = .bottom then
                if hsub1 : q.sub = .conj (.lit clsB true) (.lit other true) then
                  some (.unary x [.disj a b, .lit other true] c fun i hm z hp => by
                    rw [hca]
                    refine (hp (.disj a b) (by simp)).resolve_right fun hb => ?_
                    rw [hbLit] at hb
                    have hbot := hm.tbox q hq z (hsub1 ▸ ⟨hb, hp (.lit other true) (by simp)⟩)
                    rw [hsup] at hbot; exact hbot)
                else if hsub2 : q.sub = .conj (.lit other true) (.lit clsB true) then
                  some (.unary x [.disj a b, .lit other true] c fun i hm z hp => by
                    rw [hca]
                    refine (hp (.disj a b) (by simp)).resolve_right fun hb => ?_
                    rw [hbLit] at hb
                    have hbot := hm.tbox q hq z (hsub2 ▸ ⟨hp (.lit other true) (by simp), hb⟩)
                    rw [hsup] at hbot; exact hbot)
                else none
              else none
            else none
        | _ => none
      else none
    | _ => none) <|>
  ((st.tboxBySup.getD c []).findSome? fun ⟨q, hq⟩ =>
    if h : c = q.sup then
      match q.sub.triggeringPremises (s.known x) with
      | some support =>
        some (.unary x support.val c fun i hm z hp => h.symm ▸ hm.tbox q hq z (support.property.2 i z hp))
      | none =>
        match hng : q.sub.nominalGuard? with
        | none => none
        | some (inds, rest) =>
          inds.attach.findSome? fun ⟨a, ha⟩ =>
            if s.known x (.nom a true) then
              if htop : rest = .top then
                some (.unary x [.nom a true] c fun i hm z hp =>
                  h.symm ▸ hm.tbox q hq z
                    (Concept.nominalGuard?_sound hng i z ha (hp (.nom a true) (by simp)) (htop ▸ trivial)))
              else if s.known x rest then
                some (.unary x [.nom a true, rest] c fun i hm z hp =>
                  h.symm ▸ hm.tbox q hq z
                    (Concept.nominalGuard?_sound hng i z ha
                      (hp (.nom a true) (by simp)) (hp rest (by simp))))
              else match rest.triggeringPremises (s.known x) with
              | some supR =>
                some (.unary x (.nom a true :: supR.val) c fun i hm z hp =>
                  h.symm ▸ hm.tbox q hq z
                    (Concept.nominalGuard?_sound hng i z ha
                      (hp (.nom a true) (List.mem_cons_self ..))
                      (supR.property.2 i z fun d hd => hp d (List.mem_cons_of_mem _ hd))))
              | none => none
            else none
    else none)

private def explainLocalChoice (p : Problem) (s : Branch) (x : Nat) (a b : Concept) :
    Option (LocalLabelRule p) :=
  if b == a.dual then some (.split p x a)
  else if s.known x (.disj a b) then
    some (.binary x [.disj a b] a b fun _ _ _ hp => hp (.disj a b) (by simp))
  else p.tbox.attach.findSome? fun ⟨q, hq⟩ =>
    if q.sub.dual == a && q.sup == b then some (.gci x q hq)
    else
      match hng : q.sub.nominalGuard? with
      | some (inds, rest) =>
        if haEq : rest.dual = a then
          if hbEq : q.sup = b then
            inds.attach.findSome? fun ⟨ind, hind⟩ =>
              if s.known x (.nom ind true) then
                some (.binary x [.nom ind true] a b fun i hm z hp => by
                  subst haEq; subst hbEq
                  classical
                  rcases Classical.em (holds i z rest) with hr | hr
                  · exact Or.inr (hm.tbox q hq z
                      (Concept.nominalGuard?_sound hng i z hind (hp (.nom ind true) (by simp)) hr))
                  · exact Or.inl ((holds_dual i z rest).mpr hr))
              else none
          else none
        else none
      | none => none

/-- Resolve a `NodeClash` backward through all labels newly introduced at the head of a
    single (possibly batched) child branch. Every label in a batched `addMany` transition
    is derived directly from `s`, so resolving against each newly added premise on
    `clash.node` preserves full dependency-directed backjumping through batched steps. -/
private def resolveBatchClash {p : Problem} (st : StaticIndex p) (s child : Branch) (clash : NodeClash p) :
    Option (NodeClash p) := Id.run do
  let addedCount := child.labels.length - s.labels.length
  let newLabels := child.labels.take addedCount
  let mut cur := clash
  let mut resolvedAny := false
  for (x, c) in newLabels do
    if x == cur.node && !s.known x c && cur.premises.contains c then
      match explainLocalLabel p st s cur.node c with
      | some rule =>
        match rule.resolve [some cur] with
        | some nextClash =>
          cur := nextClash
          resolvedAny := true
        | none => return none
      | none => return none
  if resolvedAny then return some cur else return none

private theorem dataHolds_foldl_intersection {i : Interpretation datatypeMap} {y : i.Data} :
    ∀ (cs : List DataRange) (acc : DataRange),
      (∀ e ∈ cs, dataHolds i y e) → dataHolds i y acc →
      dataHolds i y (cs.foldl DataRange.intersection acc)
  | [], _, _, hacc => hacc
  | e :: tail, acc, hall, hacc =>
    dataHolds_foldl_intersection tail (.intersection acc e)
      (fun e' he' => hall e' (List.mem_cons_of_mem _ he')) ⟨hacc, hall e (List.mem_cons_self ..)⟩

/-- A data-range clash at node `x`, explained by node labels: `∃dp.d` together with the
    node's `∀dp.e` labels and the `DataPropertyRange` axioms on `dp` leave no value. The
    explanation lets backjumping skip choices on other nodes after a data clash. -/
private def dataSomeClash (p : Problem) (s : Branch) (x : Nat) (dp : IRI) (d : DataRange) :
    Option (NodeClash p) :=
  let alls : List DataRange := (s.labels.filterMap fun (y, c) => match c with
    | .dataAll r e => if y == x && r == dp then some e else none
    | _ => none).eraseDups
  let rngs : List DataRange := p.dataRanges.filterMap fun (r, e) => if r == dp then some e else none
  let comb := (alls ++ rngs).foldl DataRange.intersection d
  match compileSolvedRange comb with
  | none => none
  | some sr =>
    if hemp : sr.isEmpty = true then
      some ⟨x, .dataSome dp d :: alls.map (.dataAll dp ·), fun i hm z hp => by
        obtain ⟨y, hy, hd⟩ : ∃ y, i.dataProperties dp z y ∧ dataHolds i y d :=
          hp (.dataSome dp d) (List.mem_cons_self ..)
        apply sr.isEmpty_sound hemp i y
        refine dataHolds_foldl_intersection _ d (fun e he => ?_) hd
        rcases List.mem_append.mp he with ha | hr
        · have hall : ∀ y, i.dataProperties dp z y → dataHolds i y e :=
            hp (.dataAll dp e) (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))
          exact hall y hy
        · obtain ⟨⟨r, e'⟩, hmem, hif⟩ := List.mem_filterMap.mp hr
          by_cases hrd : r = dp
          · subst hrd
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hif
            subst hif
            exact hm.dataRanges (r, e') hmem z y hy
          · simp [hrd] at hif⟩
    else none

/-- Explain a leaf closed by a data clash through one node's labels (see `dataSomeClash`). -/
private def dataLeafClash (p : Problem) (s : Branch) : Option (NodeClash p) :=
  s.labels.findSome? fun (x, c) =>
    match c with
    | .dataSome dp d => dataSomeClash p s x dp d
    | _ => none

/-- Explain closures when the conflict contains labels newly introduced at the head of
    the child branch (including batched `addMany` transitions). More involved transitions
    keep their ordinary refutation without a reusable dependency set. -/
private def probeClash {p : Problem} (st : StaticIndex p) (s : Branch) (children : List Branch)
    (clashes : List (Option (NodeClash p))) : Option (NodeClash p) := do
  let newLabel := fun (child : Branch) (clash : NodeClash p) => do
    let (x, c) ← child.labels.head?
    if x == clash.node && !s.known x c && clash.premises.contains c then some c else none
  match children, clashes with
  | [], [] =>
    (s.labels.findSome? fun (x, c) =>
      if c == .bottom then some (.bottom p x)
      else if s.known x c.dual then some (.dual p x c)
      else none) <|> dataLeafClash p s
  | [child], [some clash] =>
    resolveBatchClash st s child clash
  | [left, right], [some a, some b] =>
    if a.node != b.node then none else
      let first ← newLabel left a
      let second ← newLabel right b
      let rule ← explainLocalChoice p s a.node first second
      rule.resolve clashes
  | _, _ => none

inductive ProbeVerdict (p : Problem) (s : Branch) where
  | model (witness : SROIQDModel)
  | closed (depth : Nat) (clash : Option (NodeClash p)) (refutes : ¬ s.Sat p)
  | unknown

inductive ProbeBranches (p : Problem) (s : Branch) (xs : List Branch) where
  | model (witness : SROIQDModel)
  | jump (depth : Nat) (clash : { _c : NodeClash p // ¬ s.Sat p })
  | closed (depth : Nat) (clashes : List (Option (NodeClash p)))
      (refutes : ∀ b ∈ xs, ¬ b.Sat p)
  | unknown

private def probeBranches {p : Problem} (s : Branch) :
    (xs : List Branch) →
    ((b : Branch) → b ∈ xs → Option Nat → ProbeVerdict p b × Option Nat) →
    Option Nat → ProbeBranches p s xs × Option Nat
  | [], _, fuel => (.closed 0 [] (fun _ h => nomatch h), fuel)
  | b :: bs, visit, fuel =>
    let (answer, fuel) := visit b (List.mem_cons_self ..) fuel
    match answer with
    | .model m => (.model m, fuel)
    | .closed depth clue refutes =>
      if let some jump := clue.bind (provedClash s) then
        (.jump depth jump, fuel)
      else
        let (tail, fuel) := probeBranches s bs (fun b' hb' f => visit b' (List.mem_cons_of_mem _ hb') f) fuel
        match tail with
        | .model m => (.model m, fuel)
        | .jump d jump => (.jump d jump, fuel)
        | .closed d clues refutesTail =>
          (.closed (max depth d) (clue :: clues) (fun branch h => by
            rcases List.mem_cons.mp h with rfl | h
            · exact refutes
            · exact refutesTail branch h), fuel)
        | .unknown => (.unknown, fuel)
    | .unknown =>
      if fuel == some 0 then (.unknown, fuel)
      else
        let (tail, fuel) := probeBranches s bs (fun b' hb' f => visit b' (List.mem_cons_of_mem _ hb') f) fuel
        match tail with
        | .model m => (.model m, fuel)
        | .jump d jump => (.jump d jump, fuel)
        | .closed .. | .unknown => (.unknown, fuel)

/-- Try a checked model of `p` guided by soft per-individual concept hints (such as
    `¬C` assertions during ABox realization). Hints that clash are automatically skipped
    or dropped on restart; any returned model is strictly verified by `checkModel p m`. -/
def proposeSoftIndividualModel (p : Problem) (indHints : List (IRI × Concept)) :
    Option {m : SROIQDModel // checkModel p m = true} := do
  let s ← initial p
  let nomMap : Std.HashMap IRI Nat := Id.run do
    let mut m : Std.HashMap IRI Nat := {}
    for (ind, x) in s.noms do
      m := m.insert ind x
    return m
  let soft := indHints.filterMap fun (ind, c) => (nomMap[ind]?).map (·, c)
  if soft.isEmpty then none
  else tryCanonicalModel p (buildStaticIndex p) s soft

/-- Hash indexes over a model, for the untrusted search guidance below (`fastEval`). The
    verified check (`checkModel`, `eval?`) is unchanged and still decides every model. -/
structure FastModel (m : SROIQDModel) where
  atoms : Std.HashSet (String × Nat)
  succ : Std.HashMap (String × Nat) (List m.graph.World)
  pred : Std.HashMap (String × Nat) (List m.graph.World)

private def FastModel.build (m : SROIQDModel) : FastModel m := Id.run do
  let mut atoms : Std.HashSet (String × Nat) := {}
  for (a, w) in m.graph.atoms do atoms := atoms.insert (a, w.val)
  let mut succ : Std.HashMap (String × Nat) (List m.graph.World) := {}
  let mut pred : Std.HashMap (String × Nat) (List m.graph.World) := {}
  for (r, x, y) in m.graph.edges do
    succ := succ.alter (r, x.val) fun o => some (y :: o.getD [])
    pred := pred.alter (r, y.val) fun o => some (x :: o.getD [])
  return { atoms, succ, pred }

/-- Untrusted fast evaluation (`eval? … = some true` on ordinary symbols): restrictions range
    over successors only; self and data concepts defer to `eval?`. -/
private def fastEval (m : SROIQDModel) (fm : FastModel m) (x : m.graph.World) : Concept → Bool
  | .top => true
  | .bottom => false
  | .lit a sign => fm.atoms.contains (a, x.val) == sign
  | .nom a sign => (x == m.indVal a) == sign
  | .conj a b => fastEval m fm x a && fastEval m fm x b
  | .disj a b => fastEval m fm x a || fastEval m fm x b
  | .some r c => (nbrs r).any fun y => fastEval m fm y c
  | .all r c => (nbrs r).all fun y => fastEval m fm y c
  | .min n r c => decide (n ≤ ((nbrs r).eraseDups.filter fun y => fastEval m fm y c).length)
  | .max n r c => decide (((nbrs r).eraseDups.filter fun y => fastEval m fm y c).length ≤ n)
  | c => eval? m x c == some true
where
  nbrs (r : OrientedRole) : List m.graph.World :=
    if r.2 then fm.pred.getD (r.1, x.val) [] else fm.succ.getD (r.1, x.val) []

/-- A TBox inclusion that the branch's extracted model violates at a node where the branch has
    not decided it. Extraction can trigger an absorbed inclusion the branch never applied, for
    instance by choosing data values that satisfy a lazily absorbed definition. -/
private def modelViolatedGCI (p : Problem) (s : Branch) : Option (Nat × Inclusion) := Id.run do
  let m := toModel p s
  let fm := FastModel.build m
  let nodes := (buildBranchIndex s).nodes
  for q in p.tbox do
    for w in m.graph.worlds do
      if fastEval m fm w q.sub && !fastEval m fm w q.sup then
        if let some n := nodes[w.val]? then
          if !(s.known n q.sup || s.known n q.sub.dual) then return some (n, q)
  return none

/-- Named classes a concept mentions. -/
private def litNames : Concept → List IRI
  | .lit a _ => [a]
  | .conj a b | .disj a b => litNames a ++ litNames b
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => litNames c
  | _ => []

/-- Definitions `A ≡ D` in the TBox (both `A ⊑ D` and `D ⊑ A`), in an order where every
    defined name in `D` comes first; definitions on a cycle are left out. -/
private def orderedDefinitions (p : Problem) : List (IRI × Concept) := Id.run do
  let fwd : Std.HashMap IRI (List Concept) := p.tbox.foldl (fun acc q => match q.sub with
    | .lit a true => acc.alter a fun o => some (q.sup :: o.getD [])
    | _ => acc) {}
  let mut defs : Std.HashMap IRI Concept := {}
  for q in p.tbox do
    if let .lit a true := q.sup then
      if (fwd.getD a []).contains q.sub && !defs.contains a then defs := defs.insert a q.sub
  let mut done : Std.HashSet IRI := {}
  let mut out : Array (IRI × Concept) := #[]
  let mut pending := defs.toList
  for _ in [:defs.size + 1] do
    let (ready, rest) := pending.partition fun (_, d) =>
      (litNames d).all fun n => !defs.contains n || done.contains n
    if ready.isEmpty then break
    for (a, d) in ready do
      out := out.push (a, d)
      done := done.insert a
    pending := rest
  return out.toList

/-- Untrusted model repair. Each definition `A ≡ D` sets `A` to exactly the worlds where `D`
    holds, in dependency order (a branch decides `A` only where it met `A` or `¬A`). Then each
    other named class `B` grows to the worlds satisfying the body of an inclusion `C ⊑ B`, to a
    fixpoint. The result is accepted only through `checkModel`. -/
private def repairNamedSups (p : Problem) (m : SROIQDModel) : SROIQDModel := Id.run do
  let defs := orderedDefinitions p
  let defined : Std.HashSet IRI := defs.foldl (fun s (a, _) => s.insert a) {}
  let gcis := p.tbox.filterMap fun q => match q.sup with
    | .lit a true => if q.sub == .top || defined.contains a then none else some (a, q.sub)
    | _ => none
  if defs.isEmpty && gcis.isEmpty then return m
  let mut cur := m
  if !defs.isEmpty then
    let mut fm := FastModel.build cur
    for (a, d) in defs do
      let mut atoms := cur.graph.worlds.foldl (fun s w => s.erase (a, w.val)) fm.atoms
      fm := { fm with atoms }
      for w in cur.graph.worlds do
        if fastEval cur fm w d then atoms := atoms.insert (a, w.val)
      fm := { fm with atoms }
    let kept := cur.graph.atoms.filter fun (a, _) => !defined.contains a
    let newAtoms := defs.flatMap fun (a, _) =>
      cur.graph.worlds.filterMap fun w => if fm.atoms.contains (a, w.val) then some (a, w) else none
    cur := { cur with graph := { cur.graph with atoms := newAtoms ++ kept } }
  for _ in [:gcis.length + 1] do
    let fm := FastModel.build cur
    let mut added : List (String × cur.graph.World) := []
    let mut addedSet : Std.HashSet (String × Nat) := {}
    for (a, sub) in gcis do
      for w in cur.graph.worlds do
        if !fm.atoms.contains (a, w.val) && !addedSet.contains (a, w.val) && fastEval cur fm w sub then
          added := (a, w) :: added
          addedSet := addedSet.insert (a, w.val)
    if added.isEmpty then break
    cur := { cur with graph := { cur.graph with atoms := added ++ cur.graph.atoms } }
  return cur

private def tryBranchModel (p : Problem) (s : Branch) (repair : Bool := false) : Option SROIQDModel :=
  let m := toModel p s
  if checkModel p m then some m
  else
    let repaired? :=
      if repair then
        let m' := repairNamedSups p m
        if checkModel p m' then some m' else none
      else none
    repaired? <|> (toBlockedModels p s).find? (checkModel p)

private def advanceDeltaCache {s b : Branch} (cache : DeltaCache s) (added : List (Nat × Concept))
    (hOld : ∀ xc ∈ s.labels, xc ∈ b.labels) (hAdded : ∀ xc ∈ added, xc ∈ b.labels)
    (hEdges : b.edges = s.edges) (openDisjs' : List (Nat × Concept × Concept)) :
    Option (DeltaCache b) :=
  if added.any (fun (_, c) => isSpecialConcept c) then none
  else
    let labels' := cache.labels.extend added hOld hAdded
    let (openDisjs'', disjsByNode') := added.foldl (fun (od, dbn) (x, c) =>
      match c with
      | .disj a d => ((x, a, d) :: od, dbn.insert x ((a, d) :: dbn.getD x []))
      | _ => (od, dbn)) (openDisjs', cache.disjsByNode)
    some {
      labels := labels'
      eidx := hEdges.symm ▸ cache.eidx
      openDisjs := openDisjs''
      disjsByNode := disjsByNode'
      dirtyLabels := added
      nodeCount := cache.nodeCount
    }

private def probeLoop (p : Problem) (st : StaticIndex p) (maxNodes : Nat) (searchModels : Bool) :
    Nat → (s : Branch) → Option Nat → Option (EdgeIndex s.edges × Bool) → Option (LabelStore s.labels) → Option (DeltaCache s) →
    Option (BranchIndex s) → ProbeVerdict p s × Option Nat
  | 0, _, fuel, _, _, _, _ => (.unknown, fuel)
  | _ + 1, _, some 0, _, _, _, _ => (.unknown, some 0)
  | depth + 1, s, fuel, edgeCache, labelCache, deltaCache?, idxCache => Id.run do
    let fuel := fuel.map (· - 1)
    let runDelta (cache : DeltaCache s) (ds : DeltaStep p s) : Option (ProbeVerdict p s × Option Nat) :=
      match ds with
      | .fallback => none
      | .closed t =>
        let (result, remaining) := probeBranches s t.branches
          (fun b _ f => probeLoop p st maxNodes searchModels depth b f none none none none) fuel
        match result with
        | .model m => some (.model m, remaining)
        | .unknown => some (.unknown, remaining)
        | .jump d clash => some (.closed (d + 1) (some clash.val) clash.property, remaining)
        | .closed d clashes refutes =>
          let learned := probeClash st s t.branches clashes
          some (.closed (d + 1) learned (fun hs => by
            obtain ⟨b, hb, hsat⟩ := t.preserves hs
            exact refutes b hb hsat), remaining)
      | .pushed1 t child added hBr hOld hAdded hEdges openDisjs' =>
        let childDelta := advanceDeltaCache cache added hOld hAdded hEdges openDisjs'
        let childEdge := some (hEdges.symm ▸ cache.eidx, true)
        let (ans, remaining) := probeLoop p st maxNodes searchModels depth child fuel childEdge none childDelta none
        match ans with
        | .model m => some (.model m, remaining)
        | .unknown => some (.unknown, remaining)
        | .closed d clue refutes =>
          if let some jump := clue.bind (provedClash s) then
            some (.closed (d + 1) (some jump.val) jump.property, remaining)
          else
            let learned := probeClash st s [child] [clue]
            some (.closed (d + 1) learned (fun hs => by
              obtain ⟨b, hb, hsat⟩ := t.preserves hs
              rw [hBr, List.mem_singleton] at hb
              exact refutes (hb ▸ hsat)), remaining)
      | .pushed2 t left right addedL addedR hBr hOldL hAddedL hEdgesL hOldR hAddedR hEdgesR openDisjs' =>
        let dL := advanceDeltaCache cache addedL hOldL hAddedL hEdgesL openDisjs'
        let eL := some (hEdgesL.symm ▸ cache.eidx, true)
        let (ansL, rem1) := probeLoop p st maxNodes searchModels depth left fuel eL none dL none
        match ansL with
        | .model m => some (.model m, rem1)
        | .closed dL' clueL refL =>
          if let some jump := clueL.bind (provedClash s) then
            some (.closed (dL' + 1) (some jump.val) jump.property, rem1)
          else
            let dR := advanceDeltaCache cache addedR hOldR hAddedR hEdgesR openDisjs'
            let eR := some (hEdgesR.symm ▸ cache.eidx, true)
            let (ansR, rem2) := probeLoop p st maxNodes searchModels depth right rem1 eR none dR none
            match ansR with
            | .model m => some (.model m, rem2)
            | .unknown => some (.unknown, rem2)
            | .closed dR' clueR refR =>
              if let some jump := clueR.bind (provedClash s) then
                some (.closed (dR' + 1) (some jump.val) jump.property, rem2)
              else
                let learned := probeClash st s [left, right] [clueL, clueR]
                some (.closed (max dL' dR' + 1) learned (fun hs => by
                  obtain ⟨b, hb, hsat⟩ := t.preserves hs
                  rw [hBr] at hb
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                  rcases hb with rfl | rfl
                  · exact refL hsat
                  · exact refR hsat), rem2)
        | .unknown =>
          if rem1 == some 0 then some (.unknown, rem1)
          else
            let dR := advanceDeltaCache cache addedR hOldR hAddedR hEdgesR openDisjs'
            let eR := some (hEdgesR.symm ▸ cache.eidx, true)
            let (ansR, rem2) := probeLoop p st maxNodes searchModels depth right rem1 eR none dR none
            match ansR with
            | .model m => some (.model m, rem2)
            | .closed dR' clueR _ =>
              if let some jump := clueR.bind (provedClash s) then
                some (.closed (dR' + 1) (some jump.val) jump.property, rem2)
              else some (.unknown, rem2)
            | .unknown => some (.unknown, rem2)
    if let some dcache := deltaCache? then
      if searchModels && dcache.nodeCount > maxNodes then return (.unknown, fuel)
      if let some ans := runDelta dcache (nextDelta p st s dcache) then
        return ans
    let isSmall := s.labels.length ≤ 16 && p.tbox.length ≤ 16 && s.edges.length ≤ 16 &&
      p.rules.length ≤ 16 && p.chains.length ≤ 16
    let stepRes : NextStep p s :=
      if isSmall then
        match nextSmall p s maxNodes (deferAbsorbed := true) with
        | some t => .changedEdges t (fastNodeCount s)
        | none => .done (fastNodeCount s)
      else
        nextWith p st s maxNodes (deferAbsorbed := true) edgeCache
          (deltaCache?.map (·.labels) <|> labelCache)
          (if deltaCache?.isSome then none else idxCache)
    let curNodes := match stepRes with
      | .sameEdges _ _ _ _ _ n | .changedEdges _ n | .done n => n
      | .enterDelta c _ => c.nodeCount
    if searchModels && curNodes > maxNodes then
      return (.unknown, fuel)
    match stepRes with
    | .done _ =>
      if searchModels then
        if let some m := tryBranchModel p s (repair := true) then return (.model m, fuel)
      -- Repair the inclusion the extracted model violates, if the branch left it undecided.
      let guided : Option (Transition p s) :=
        if searchModels then (modelViolatedGCI p s).bind fun (x, q) => gciSplitAt p s x q else none
      -- Otherwise, a complete branch without a model because a data range is outside the range
      -- solver: skip GCI splitting on this branch (do not zero global fuel so sibling branches
      -- without the unsolved data constraint can still yield a model).
      if guided.isNone && searchModels && hasUnsolvedDataLabel s then return (.unknown, fuel)
      let some t := guided <|> undecidedGCIFallback p s (buildBranchIndex s).nodes | return (.unknown, fuel)
      let (result, remaining) := probeBranches s t.branches
        (fun b _ f => probeLoop p st maxNodes searchModels depth b f none none none none) fuel
      match result with
      | .model m => return (.model m, remaining)
      | .unknown => return (.unknown, remaining)
      | .jump d clash => return (.closed (d + 1) (some clash.val) clash.property, remaining)
      | .closed d clashes refutes =>
        let learned := probeClash st s t.branches clashes
        return (.closed (d + 1) learned (fun hs => by
          obtain ⟨b, hb, hsat⟩ := t.preserves hs
          exact refutes b hb hsat), remaining)
    | .enterDelta dcache ds =>
      match runDelta dcache ds with
      | some ans => return ans
      | none => return (.unknown, fuel)
    | .sameEdges ⟨t, facts⟩ eidx idx labels edgesSat _ =>
      let (result, remaining) := probeBranches s t.branches
        (fun b hb f =>
          let ⟨he, hl⟩ := facts b hb
          probeLoop p st maxNodes searchModels depth b f (some (he.symm ▸ eidx, edgesSat))
            (some (labels.extendSuffix hl)) none (some (extendBranchIndex idx b he hl))) fuel
      match result with
      | .model m => return (.model m, remaining)
      | .unknown => return (.unknown, remaining)
      | .jump d clash => return (.closed (d + 1) (some clash.val) clash.property, remaining)
      | .closed d clashes refutes =>
        let learned := probeClash st s t.branches clashes
        return (.closed (d + 1) learned (fun hs => by
          obtain ⟨b, hb, hsat⟩ := t.preserves hs
          exact refutes b hb hsat), remaining)
    | .changedEdges t _ =>
      let tryEarlyModel := searchModels && match t.branches with
        | [u] =>
          u.expanded.length > s.expanded.length &&
          let nextNodes := fastNodeCount u
          nextNodes > curNodes && (curNodes ≤ 32 || curNodes % 16 == 0)
        | _ => false
      if tryEarlyModel then
        if let some m := tryBranchModel p s then return (.model m, fuel)
      let (result, remaining) := probeBranches s t.branches
        (fun b _ f => probeLoop p st maxNodes searchModels depth b f none none none none) fuel
      match result with
      | .model m => return (.model m, remaining)
      | .unknown => return (.unknown, remaining)
      | .jump d clash => return (.closed (d + 1) (some clash.val) clash.property, remaining)
      | .closed d clashes refutes =>
        let learned := probeClash st s t.branches clashes
        return (.closed (d + 1) learned (fun hs => by
          obtain ⟨b, hb, hsat⟩ := t.preserves hs
          exact refutes b hb hsat), remaining)

def probe (p : Problem) (maxNodes : Nat) (searchModels : Bool)
    (depth : Nat) (s : Branch) (fuel : Option Nat) (succFirst : Bool := false) :
    ProbeVerdict p s × Option Nat :=
  let st := { buildStaticIndex p with succFirst }
  if searchModels && s.noms.length + s.anons.length + 1 ≤ maxNodes &&
      (p.tbox.length > 4 || p.rules.length > 4 || s.labels.length > 4 || !s.noms.isEmpty) then
    match Observability.timed "tableau.canonical_model" (fun _ => tryCanonicalModel p st s)
        (fun r => [("found", .bool r.isSome)]) with
    | some m => (.model m.val, fuel)
    | none => probeLoop p st maxNodes searchModels depth s fuel none none none none
  else
    probeLoop p st maxNodes searchModels depth s fuel none none none none

def checkEvidence (p : Problem) (maxNodes : Nat) : Evidence → Bool
  | .model m => checkModel p m
  | .refutation d succFirst =>
    match initial p with
    | some s =>
      match (probe p maxNodes false d s none succFirst).1 with
      | .closed .. => true
      | _ => checkClosed p maxNodes d s
    | none => false

def evidenceClaim (p : Problem) (e : Evidence) : Prop :=
  if e.isModel then p.Sat else ¬ p.Sat

/-- Whether a concept mentions an object restriction (`∃`, `∀`, `≥`, `≤`). -/
private def hasObjRestriction : Concept → Bool
  | .some .. | .all .. | .min .. | .max .. => true
  | .conj a b | .disj a b => hasObjRestriction a || hasObjRestriction b
  | _ => false

/-- Only object restrictions create successors, and the two rule orders differ only in when
    successors are created: without any, both orders run the same search. -/
private def ordersDiffer (p : Problem) : Bool :=
  hasObjRestriction p.root ||
  p.tbox.any (fun q => hasObjRestriction q.sub || hasObjRestriction q.sup) ||
  p.classAssertions.any (fun a => hasObjRestriction a.2)

/-- Bounded evidence search that returns a kernel-checked claim directly, avoiding a second
    search when the first run closes the tableau with a refutation. -/
def proposeCheckedWithVisits (p : Problem) (limits : Limits) :
    Option { e : Evidence // evidenceClaim p e } × Nat :=
  match hi : initial p with
  | none => (none, 0)
  | some s =>
    -- Successors first (dependency-directed backjumping across irrelevant splits), then the
    -- split-first order (fewer live nodes before merges), each with the full budget.
    let run (succFirst : Bool) : Option { e : Evidence // evidenceClaim p e } × Nat :=
      let (verdict, remaining) := probe p limits.worlds true limits.depth s (some limits.visits) succFirst
      let visits := limits.visits - remaining.getD limits.visits
      match verdict with
      | .model m =>
        if hm : checkModel p m then
          (some ⟨.model m, checkModel_sound hm⟩, visits)
        else
          (none, visits)
      | .closed depth _ refutes =>
        (some ⟨.refutation depth succFirst, fun hp => refutes (initial_sat hi hp)⟩, visits)
      | .unknown => (none, visits)
    match run true with
    | (some ev, v) => (some ev, v)
    | (none, v₁) =>
      if !ordersDiffer p then (none, v₁) else
      let (r, v₂) := run false
      (r, v₁ + v₂)

def proposeChecked (p : Problem) (limits : Limits) :
    Option { e : Evidence // evidenceClaim p e } :=
  (proposeCheckedWithVisits p limits).1

/-- Bounded evidence search and the number of tableau visits consumed. -/
@[inline] def proposeWithVisits (p : Problem) (limits : Limits) : Option Evidence × Nat :=
  match initial p with
  | none => (none, 0)
  | some s =>
    -- Successors first (dependency-directed backjumping across irrelevant splits), then the
    -- split-first order (fewer live nodes before merges), each with the full budget.
    let run (succFirst : Bool) : Option Evidence × Nat :=
      let (verdict, remaining) := probe p limits.worlds true limits.depth s (some limits.visits) succFirst
      let visits := limits.visits - remaining.getD limits.visits
      match verdict with
      | .model m => (some (.model m), visits)
      | .closed depth .. => (some (.refutation depth succFirst), visits)
      | .unknown => (none, visits)
    match run true with
    | (some ev, v) => (some ev, v)
    | (none, v₁) =>
      if !ordersDiffer p then (none, v₁) else
      let (r, v₂) := run false
      (r, v₁ + v₂)

def propose (p : Problem) (limits : Limits) : Option Evidence :=
  (proposeWithVisits p limits).1

/-- Certified ontology consistency over OWL 2 Direct Semantics (`datatypeMap`). -/
def checkConsistency (p : Problem) (maxNodes : Nat) (e : Evidence) : Bool :=
  p.checkSimple && (p.root == .top) && checkEvidence p maxNodes e

structure InclusionEvidence where
  counterexample : Evidence
  inclusion : Evidence

def InclusionEvidence.verdict (e : InclusionEvidence) : InclusionVerdict :=
  match e.counterexample.isModel, e.inclusion.isModel with
  | false, true => .entailed
  | true, false => .refuted
  | true, true => .independent
  | false, false => .inconsistent

def counterProblem (p : Problem) (q : Inclusion) : Problem :=
  { p with root := .conj q.sub q.sup.dual }

def inclusionProblem (p : Problem) (q : Inclusion) : Problem :=
  { p with tbox := q :: p.tbox, root := .top }

def checkInclusion (p : Problem) (q : Inclusion) (maxNodes : Nat) (e : InclusionEvidence) : Bool :=
  q.sub.hasNoAnon && q.sup.hasNoAnon &&
  (inclusionProblem p q).checkSimple &&
  checkEvidence (counterProblem p q) maxNodes e.counterexample &&
  checkEvidence (inclusionProblem p q) maxNodes e.inclusion

def verdictClaim (p : Problem) (q : Inclusion) : InclusionVerdict → Prop
  | .entailed => Satisfiable datatypeMap p.toOntology ∧
      Entails datatypeMap p.toOntology [.subClassOf q.sub.toClassExpr q.sup.toClassExpr]
  | .refuted => Satisfiable datatypeMap p.toOntology ∧
      ¬ Satisfiable datatypeMap (inclusionProblem p q).toOntology
  | .independent => ¬ Entails datatypeMap p.toOntology [.subClassOf q.sub.toClassExpr q.sup.toClassExpr] ∧
      Satisfiable datatypeMap (inclusionProblem p q).toOntology
  | .inconsistent => ¬ Satisfiable datatypeMap p.toOntology

end Sabrina.OWL2.SROIQD
