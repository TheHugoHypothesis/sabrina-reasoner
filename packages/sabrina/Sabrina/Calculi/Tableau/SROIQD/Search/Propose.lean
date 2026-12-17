import Sabrina.Calculi.Tableau.SROIQD.Search.MergeAndNext
import Sabrina.Observability.Trace

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole InclusionVerdict)
open Sabrina.RoleChains (Graph)
open Sabrina.OWL2.Datatypes (Value FloatVal DateTimeVal datatypeMap decodeLiteral samplePattern)
open Sabrina.OWL2.DataRanges (compile compileSolvedRange SolvedRange)

private local instance : Hashable DataRange := ⟨hashDataRange⟩
private local instance : Hashable Concept := ⟨hashConcept⟩
private local instance : LawfulHashable DataRange := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩
private local instance : LawfulHashable Concept := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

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

theorem checkClosed_sound {p : Problem} {maxNodes depth : Nat} {s : Branch}
    (h : checkClosed p maxNodes depth s = true) : ¬ s.Sat p := by
  induction depth generalizing s with
  | zero => cases h
  | succ n ih =>
    intro hs
    simp only [checkClosed] at h
    split at h
    · contradiction
    · rename_i t _
      obtain ⟨u, hu, hmodel⟩ := t.preserves hs
      exact ih (List.all_eq_true.mp h u hu) hmodel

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

private inductive ProbeVerdict (p : Problem) (s : Branch) where
  | model (witness : SROIQDModel)
  | closed (depth : Nat) (clash : Option (NodeClash p)) (refutes : ¬ s.Sat p)
  | unknown

private inductive ProbeBranches (p : Problem) (s : Branch) (xs : List Branch) where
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

private def isTriggeredCanon (labelSet : PackedIndex Nat Concept)
    (outAdj inAdj : Std.HashMap (IRI × Nat) (List Nat))
    (edgeSet : Std.HashSet (IRI × Nat × Nat))
    (dataByPropNode : Std.HashMap (IRI × Nat) (List Value))
    (x : Nat) : Concept → Bool
  | .top => true
  | .bottom => false
  | .lit a true => labelSet.containsAt x (.lit a true)
  | .nom a true => labelSet.containsAt x (.nom a true)
  | .self r true =>
    labelSet.containsAt x (.self r true) ||
    (if r.2 then edgeSet.contains (r.1, x, x) else edgeSet.contains (r.1, x, x))
  | .dataValue dp l true =>
    labelSet.containsAt x (.dataValue dp l true) ||
    match decodeLiteral l with
    | some v => (dataByPropNode.getD (dp, x) []).contains v
    | none => false
  | .conj a b =>
    isTriggeredCanon labelSet outAdj inAdj edgeSet dataByPropNode x a &&
    isTriggeredCanon labelSet outAdj inAdj edgeSet dataByPropNode x b
  | .disj a b =>
    isTriggeredCanon labelSet outAdj inAdj edgeSet dataByPropNode x a ||
    isTriggeredCanon labelSet outAdj inAdj edgeSet dataByPropNode x b
  | .some r body =>
    labelSet.containsAt x (.some r body) ||
    (if r.2 then inAdj.getD (r.1, x) [] else outAdj.getD (r.1, x) []).any fun y =>
      isTriggeredCanon labelSet outAdj inAdj edgeSet dataByPropNode y body
  | .min n r body =>
    n == 0 ||
    labelSet.containsAt x (.min n r body) ||
    ((if r.2 then inAdj.getD (r.1, x) [] else outAdj.getD (r.1, x) []).filter fun y =>
      isTriggeredCanon labelSet outAdj inAdj edgeSet dataByPropNode y body).length ≥ n
  | .dataSome dp d =>
    labelSet.containsAt x (.dataSome dp d) ||
    (dataByPropNode.getD (dp, x) []).any fun v =>
      d == .datatype literalDatatype ||
      match compile d with | some comp => comp.holds v | none => false
  | .dataMin n dp d =>
    n == 0 ||
    labelSet.containsAt x (.dataMin n dp d) ||
    ((dataByPropNode.getD (dp, x) []).filter fun v =>
      d == .datatype literalDatatype ||
      match compile d with | some comp => comp.holds v | none => false).length ≥ n
  | c => labelSet.containsAt x c

private def walkCanonTargets (outAdj inAdj : Std.HashMap (IRI × Nat) (List Nat))
    (x : Nat) : List OrientedRole → List Nat
  | [] => [x]
  | r :: rs =>
    (if r.2 then inAdj.getD (r.1, x) [] else outAdj.getD (r.1, x) []).flatMap fun y =>
      walkCanonTargets outAdj inAdj y rs

private def disjKnownCanon (labelSet : PackedIndex Nat Concept) (x : Nat) : Concept → Bool
  | .disj a b => disjKnownCanon labelSet x a || disjKnownCanon labelSet x b
  | .top => true
  | c => labelSet.containsAt x c

/-- Precompute told class ancestors `A ⊑* B` from `p.tbox` for inherited disjointness
    lookahead inside `tryCanonicalModel`. -/
private def buildClassAncestors (p : Problem) : Std.HashMap IRI (List IRI) := Id.run do
  let mut direct : Std.HashMap IRI (List IRI) := {}
  for q in p.tbox do
    match q.sub, q.sup with
    | .lit a true, .lit b true =>
      direct := direct.insert a (b :: direct.getD a [])
    | .lit a true, .conj b c =>
      for ⟨d, _⟩ in collectConjLeaves (.conj b c) do
        match d with
        | .lit b' true => direct := direct.insert a (b' :: direct.getD a [])
        | _ => pure ()
    | _, _ => pure ()
  let mut anc : Std.HashMap IRI (List IRI) := {}
  for (root, _) in direct do
    let mut visited : Std.HashSet IRI := {}
    let mut stack : List IRI := [root]
    let mut out : List IRI := []
    while !stack.isEmpty do
      match stack with
      | [] => break
      | cur :: rest =>
        stack := rest
        if !visited.contains cur then
          visited := visited.insert cur
          out := cur :: out
          for sup in direct.getD cur [] do
            if !visited.contains sup then stack := sup :: stack
    anc := anc.insert root out
  return anc

private def hasNegOrAll : Concept → Bool
  | .lit _ false | .nom _ false | .all .. | .max .. | .self _ false
  | .dataAll .. | .dataMax .. | .dataValue _ _ false => true
  | .conj a b | .disj a b => hasNegOrAll a || hasNegOrAll b
  | .some _ b | .min _ _ b => hasNegOrAll b
  | _ => false

private partial def holdsInCanonState
    (lSet : PackedIndex Nat Concept)
    (oAdj iAdj : Std.HashMap (IRI × Nat) (List Nat))
    (eSet : Std.HashSet (IRI × Nat × Nat))
    (dByPN : Std.HashMap (IRI × Nat) (List Value))
    (x : Nat) : Concept → Bool
  | .top => true
  | .bottom => false
  | .lit cls true => lSet.containsAt x (.lit cls true)
  | .lit cls false => !lSet.containsAt x (.lit cls true)
  | .nom ind true => lSet.containsAt x (.nom ind true)
  | .nom ind false => !lSet.containsAt x (.nom ind true)
  | .self r true => eSet.contains (r.1, x, x)
  | .self r false => !eSet.contains (r.1, x, x)
  | .conj a b =>
    holdsInCanonState lSet oAdj iAdj eSet dByPN x a &&
    holdsInCanonState lSet oAdj iAdj eSet dByPN x b
  | .disj a b =>
    holdsInCanonState lSet oAdj iAdj eSet dByPN x a ||
    holdsInCanonState lSet oAdj iAdj eSet dByPN x b
  | .some r body =>
    (if r.2 then iAdj.getD (r.1, x) [] else oAdj.getD (r.1, x) []).any fun y =>
      holdsInCanonState lSet oAdj iAdj eSet dByPN y body
  | .all r body =>
    (if r.2 then iAdj.getD (r.1, x) [] else oAdj.getD (r.1, x) []).all fun y =>
      holdsInCanonState lSet oAdj iAdj eSet dByPN y body
  | .min n r body =>
    ((if r.2 then iAdj.getD (r.1, x) [] else oAdj.getD (r.1, x) []).filter fun y =>
      holdsInCanonState lSet oAdj iAdj eSet dByPN y body).length ≥ n
  | .max n r body =>
    ((if r.2 then iAdj.getD (r.1, x) [] else oAdj.getD (r.1, x) []).filter fun y =>
      holdsInCanonState lSet oAdj iAdj eSet dByPN y body).length ≤ n
  | c => isTriggeredCanon lSet oAdj iAdj eSet dByPN x c

/-- Single attempt of untrusted canonical-witness-reuse finite model proposal,
    respecting `banned` disjunction choices from earlier conflict-driven attempts.
    Returns `.ok m` if `checkModel p m = true`, or `.error newlyBanned` on clash. -/
private def tryCanonicalModelAttempt (p : Problem) (st : StaticIndex p)
    (ancestors : Std.HashMap IRI (List IRI)) (s : Branch)
    (banned : Std.HashSet (Nat × Concept))
    (softLabels : List (Nat × Concept) := []) :
    Except (List (Nat × Concept)) {m : SROIQDModel // checkModel p m = true} := Id.run do
  -- Identify roles whose superproperties have an inverse upper-bound restriction
  -- (cannot share one witness across distinct sources) or forward functional restriction
  -- (must reuse an existing filler on the same source rather than creating a second one).
  let mut invFuncRoles : Std.HashSet OrientedRole := {}
  let mut funcSuper : Std.HashMap OrientedRole (List OrientedRole) := {}
  let mut funcRoles : Std.HashSet OrientedRole := {}
  let negLHSGCIs := p.tbox.filter fun q => hasNegOrAll q.sub
  for q in p.tbox do
    for ⟨d, _⟩ in collectConjLeaves q.sup do
      match d with
      | .max _ r _ =>
        invFuncRoles := invFuncRoles.insert (r.1, !r.2)
        funcRoles := funcRoles.insert r
        funcSuper := funcSuper.insert r (r :: funcSuper.getD r [])
      | _ => pure ()
  -- Close `invFuncRoles` and `funcRoles` backward along `p.rules` (if `s ⊑ t` and `t` is bounded, `s` is too)
  let mut rfChanged := true
  let mut rfIter := 0
  while rfChanged && rfIter < p.rules.length + 2 do
    rfChanged := false
    rfIter := rfIter + 1
    for (r, t) in p.rules do
      if invFuncRoles.contains t && !invFuncRoles.contains r then
        invFuncRoles := invFuncRoles.insert r
        rfChanged := true
      let tFlip : OrientedRole := (t.1, !t.2)
      let rFlip : OrientedRole := (r.1, !r.2)
      if invFuncRoles.contains tFlip && !invFuncRoles.contains rFlip then
        invFuncRoles := invFuncRoles.insert rFlip
        rfChanged := true
      if funcRoles.contains t then
        if !funcRoles.contains r then
          funcRoles := funcRoles.insert r
          rfChanged := true
        for fs in funcSuper.getD t [] do
          if !(funcSuper.getD r []).contains fs then
            funcSuper := funcSuper.insert r (fs :: funcSuper.getD r [])
            rfChanged := true
      if funcRoles.contains tFlip then
        if !funcRoles.contains rFlip then
          funcRoles := funcRoles.insert rFlip
          rfChanged := true
        for fs in funcSuper.getD tFlip [] do
          if !(funcSuper.getD rFlip []).contains fs then
            funcSuper := funcSuper.insert rFlip (fs :: funcSuper.getD rFlip [])
            rfChanged := true
  let mut irreflAsym : Std.HashSet IRI := {}
  for r in p.chars.irreflexive do irreflAsym := irreflAsym.insert r
  for r in p.chars.asymmetric do irreflAsym := irreflAsym.insert r
  -- Initialize mutable canonical state from `s`
  let mut nodeSet : Std.HashSet Nat := {}
  let mut nodes : Array Nat := #[]
  let mut maxNode : Nat := 0
  let mut labelSet : PackedIndex Nat Concept := PackedIndex.empty s.labels.length
  let mut labelsByNode : Std.HashMap Nat (List Concept) := {}
  let mut classNodes : Std.HashMap IRI (List Nat) := {}
  let mut negClassNodes : Std.HashMap IRI (List Nat) := {}
  let mut nomNodes : Std.HashMap (String × String) (List Nat) := {}
  let mut someLabels : Array (Nat × OrientedRole × Concept) := #[]
  let mut minLabels : Array (Nat × Nat × OrientedRole × Concept) := #[]
  let mut allLabels : Std.HashMap (OrientedRole × Nat) (List Concept) := {}
  let mut disjLabels : Array (Nat × Concept × Concept) := #[]
  let mut edgeSet : Std.HashSet (IRI × Nat × Nat) := {}
  let mut outAdj : Std.HashMap (IRI × Nat) (List Nat) := {}
  let mut inAdj : Std.HashMap (IRI × Nat) (List Nat) := {}
  let mut edgesByRole : Std.HashMap IRI (List (Nat × Nat)) := {}
  let mut roleSources : Std.HashMap OrientedRole (List Nat) := {}
  let mut dataByPropNode : Std.HashMap (IRI × Nat) (List Value) := {}
  let mut dataTouchNodes : Std.HashMap IRI (List Nat) := {}
  let mut dataEdges := s.dataEdges
  let mut negDataEdges := s.negDataEdges
  let mut dataConstraints := s.dataConstraints
  let mut dataConstraintSet : Std.HashSet (Nat × IRI × DataRange) := {}
  for dc in s.dataConstraints do dataConstraintSet := dataConstraintSet.insert dc
  for (dp, x, v) in s.dataEdges do
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; nodes := nodes.push x; if x > maxNode then maxNode := x
    dataByPropNode := dataByPropNode.insert (dp, x) (v :: dataByPropNode.getD (dp, x) [])
    dataTouchNodes := dataTouchNodes.insert dp (x :: dataTouchNodes.getD dp [])
  let mut nomNodeMap : Std.HashMap IRI Nat := {}
  for (ind, x) in s.noms do
    nomNodeMap := nomNodeMap.insert ind x
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; nodes := nodes.push x; if x > maxNode then maxNode := x
  for (_, x) in s.anons do
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; nodes := nodes.push x; if x > maxNode then maxNode := x
  for (x, y) in s.unequal do
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; nodes := nodes.push x; if x > maxNode then maxNode := x
    if !nodeSet.contains y then nodeSet := nodeSet.insert y; nodes := nodes.push y; if y > maxNode then maxNode := y
  for (_, x, y) in s.negEdges do
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; nodes := nodes.push x; if x > maxNode then maxNode := x
    if !nodeSet.contains y then nodeSet := nodeSet.insert y; nodes := nodes.push y; if y > maxNode then maxNode := y
  for (r, x, y) in s.edges do
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; nodes := nodes.push x; if x > maxNode then maxNode := x
    if !nodeSet.contains y then nodeSet := nodeSet.insert y; nodes := nodes.push y; if y > maxNode then maxNode := y
    if !edgeSet.contains (r, x, y) then
      edgeSet := edgeSet.insert (r, x, y)
      outAdj := outAdj.insert (r, x) (y :: outAdj.getD (r, x) [])
      inAdj := inAdj.insert (r, y) (x :: inAdj.getD (r, y) [])
      edgesByRole := edgesByRole.insert r ((x, y) :: edgesByRole.getD r [])
      roleSources := roleSources.insert (r, false) (x :: roleSources.getD (r, false) [])
      roleSources := roleSources.insert (r, true) (y :: roleSources.getD (r, true) [])
  let mut pendingLabels : Array (Nat × Concept) := #[]
  for (x, c) in s.labels do
    if !nodeSet.contains x then nodeSet := nodeSet.insert x; nodes := nodes.push x; if x > maxNode then maxNode := x
    pendingLabels := pendingLabels.push (x, c)
  let mut nextNode := maxNode + 1
  let origNodes := nodes.size
  let maxNewNodes := max 512 (origNodes * 4)
  let mut canonWit1 : Std.HashMap (OrientedRole × Concept × List Concept) Nat := {}
  let mut canonWit2 : Std.HashMap (OrientedRole × Concept × List Concept) Nat := {}
  let mut nodeParent : Std.HashMap Nat Nat := {}
  let mut nodeChoices : Std.HashMap Nat (List Concept) := {}
  let mut clashNodes : Std.HashSet Nat := {}
  let mut clashed := false
  let mut edgesChanged := true
  let mut labelsChanged := true
  let mut softApplied := softLabels.isEmpty
  let rec flattenDisj : Concept → List Concept
    | .disj a b => flattenDisj a ++ flattenDisj b
    | .bottom => []
    | c => [c]
  -- Helper: check if adding `cand` to node `x` causes an immediate local contradiction
  -- (including superclass closure, `isTriggeredCanon` GCIs, inherited binary disjointness, and unit propagation)
  let localSafe (lSet : PackedIndex Nat Concept) (lByNode : Std.HashMap Nat (List Concept))
      (oAdj iAdj : Std.HashMap (IRI × Nat) (List Nat)) (eSet : Std.HashSet (IRI × Nat × Nat))
      (dByPN : Std.HashMap (IRI × Nat) (List Value))
      (x : Nat) (cand : Concept) : Bool := Id.run do
    if banned.contains (x, cand) then return false
    let mut loc : Std.HashSet Concept := {}
    let mut nodeDisjs : List (Concept × Concept) := []
    for c in lByNode.getD x [] do
      loc := loc.insert c
      match c with
      | .disj a b => nodeDisjs := (a, b) :: nodeDisjs
      | _ => pure ()
    let rec trigLoc (locSet : Std.HashSet Concept) : Concept → Bool
      | .top => true
      | .bottom => false
      | .conj a b => trigLoc locSet a && trigLoc locSet b
      | .disj a b => trigLoc locSet a || trigLoc locSet b
      | .some r body =>
        locSet.contains (.some r body) ||
        (if r.2 then iAdj.getD (r.1, x) [] else oAdj.getD (r.1, x) []).any fun y =>
          isTriggeredCanon lSet oAdj iAdj eSet dByPN y body
      | c => locSet.contains c
    let refuted (locSet : Std.HashSet Concept) : Concept → Bool
      | .bottom => true
      | .lit cls true =>
        let ancs := ancestors.getD cls [cls]
        ancs.any fun a =>
          locSet.contains (.lit a false) ||
          (st.disjMap.getD a []).any fun ⟨(other, _), _⟩ => locSet.contains (.lit other true)
      | c => locSet.contains c.dual
    let mut work : List Concept := [cand]
    let mut steps := 0
    while !work.isEmpty && steps < 64 do
      steps := steps + 1
      let mut nextWork : List Concept := []
      for c in work do
        for ⟨d, _⟩ in collectConjLeaves c do
          if d == .bottom then return false
          if loc.contains d.dual then return false
          if !loc.contains d then
            loc := loc.insert d
            match d with
            | .disj a b => nodeDisjs := (a, b) :: nodeDisjs
            | .lit cls true =>
              for ⟨(other, _), _⟩ in st.disjMap.getD cls [] do
                if loc.contains (.lit other true) then return false
              for ⟨q, _⟩ in st.classGCIs.getD cls [] do
                if !loc.contains q.sup && trigLoc loc q.sub then
                  nextWork := q.sup :: nextWork
            | .nom _ true =>
              if !lSet.containsAt x d then return false
            | .all r body =>
              let nbs := if r.2 then iAdj.getD (r.1, x) [] else oAdj.getD (r.1, x) []
              if nbs.any (fun y => lSet.containsAt y body.dual) then return false
            | _ => pure ()
      if nextWork.isEmpty then
        -- Unit-propagate node `x`'s disjunctions inside `loc`
        for (a, b) in nodeDisjs do
          let knownA := (flattenDisj a).any (loc.contains ·)
          let knownB := (flattenDisj b).any (loc.contains ·)
          if knownA || knownB then continue
          let refA := (flattenDisj a).all (refuted loc)
          let refB := (flattenDisj b).all (refuted loc)
          if refA && refB then return false
          else if refA && !loc.contains b then nextWork := b :: nextWork
          else if refB && !loc.contains a then nextWork := a :: nextWork
      work := nextWork
    return true
  let failClash (nc : Std.HashMap Nat (List Concept)) (np : Std.HashMap Nat Nat)
      (cns : Std.HashSet Nat) : List (Nat × Concept) := Id.run do
    let mut out : List (Nat × Concept) := []
    for x in cns do
      let localCs := nc.getD x []
      if !localCs.isEmpty then
        for c in localCs do
          out := (x, c) :: out
      else
        let mut cur := x
        for _ in [:4] do
          match np[cur]? with
          | some par =>
            let pCs := nc.getD par []
            if !pCs.isEmpty then
              for c in pCs do
                out := (par, c) :: out
              break
            cur := par
          | none => break
    if out.isEmpty then
      for (x, cs) in nc do
        if let some c := cs.head? then
          out := (x, c) :: out
    return out
  for _round in [:512] do
    if clashed then return .error (failClash nodeChoices nodeParent clashNodes)
    -- 1. Drain pendingLabels (unpacking conjunctions and indexing)
    let mut pIdx := 0
    while h : pIdx < pendingLabels.size do
      let (x, c) := pendingLabels[pIdx]
      pIdx := pIdx + 1
      if c == .top || labelSet.containsAt x c then continue
      labelSet := labelSet.insert x c
      labelsByNode := labelsByNode.insert x (c :: labelsByNode.getD x [])
      labelsChanged := true
      for ⟨d, _⟩ in collectConjLeaves c do
        if d == .bottom then
          clashed := true; clashNodes := clashNodes.insert x; continue
        if labelSet.containsAt x d.dual then
          clashed := true; clashNodes := clashNodes.insert x; continue
        let isNew := d == c || !labelSet.containsAt x d
        if isNew then
          if d != c then
            labelSet := labelSet.insert x d
            labelsByNode := labelsByNode.insert x (d :: labelsByNode.getD x [])
          match d with
          | .lit cls true =>
            classNodes := classNodes.insert cls (x :: classNodes.getD cls [])
            for ⟨(other, _), _⟩ in st.disjMap.getD cls [] do
              if labelSet.containsAt x (.lit other true) then
                clashed := true; clashNodes := clashNodes.insert x
          | .lit cls false =>
            negClassNodes := negClassNodes.insert cls (x :: negClassNodes.getD cls [])
          | .nom ind true =>
            let k := indKey ind
            nomNodes := nomNodes.insert k (x :: nomNodes.getD k [])
          | .some r body => someLabels := someLabels.push (x, r, body)
          | .min (n + 1) r body => minLabels := minLabels.push (x, n + 1, r, body)
          | .all r body =>
            allLabels := allLabels.insert (r, x) (body :: allLabels.getD (r, x) [])
            for y in (if r.2 then inAdj.getD (r.1, x) [] else outAdj.getD (r.1, x) []) do
              if !labelSet.containsAt y body then
                pendingLabels := pendingLabels.push (y, body)
          | .disj a b => disjLabels := disjLabels.push (x, a, b)
          | .self r true =>
            let rn := r.1
            if !edgeSet.contains (rn, x, x) then
              edgeSet := edgeSet.insert (rn, x, x)
              outAdj := outAdj.insert (rn, x) (x :: outAdj.getD (rn, x) [])
              inAdj := inAdj.insert (rn, x) (x :: inAdj.getD (rn, x) [])
              edgesByRole := edgesByRole.insert rn ((x, x) :: edgesByRole.getD rn [])
              roleSources := roleSources.insert (rn, false) (x :: roleSources.getD (rn, false) [])
              roleSources := roleSources.insert (rn, true) (x :: roleSources.getD (rn, true) [])
              edgesChanged := true
          | .dataAll dp dr =>
            if !dataConstraintSet.contains (x, dp, dr) then
              dataConstraintSet := dataConstraintSet.insert (x, dp, dr)
              dataConstraints := (x, dp, dr) :: dataConstraints
          | .dataSome dp _ | .dataMin _ dp _ =>
            dataTouchNodes := dataTouchNodes.insert dp (x :: dataTouchNodes.getD dp [])
          | .dataValue dp l true =>
            if let some v := decodeLiteral l then
              if !(dataByPropNode.getD (dp, x) []).contains v then
                dataEdges := (dp, x, v) :: dataEdges
                dataByPropNode := dataByPropNode.insert (dp, x) (v :: dataByPropNode.getD (dp, x) [])
                dataTouchNodes := dataTouchNodes.insert dp (x :: dataTouchNodes.getD dp [])
          | .dataValue dp l false =>
            if let some v := decodeLiteral l then
              if !negDataEdges.contains (dp, x, v) then
                negDataEdges := (dp, x, v) :: negDataEdges
          | _ => pure ()
    pendingLabels := #[]
    if clashed then return .error (failClash nodeChoices nodeParent clashNodes)
    -- 2. Close edges under reflexive, rules, and chains when edges changed
    if edgesChanged then
      edgesChanged := false
      labelsChanged := true
      let mut eLoop := true
      let mut eIter := 0
      while eLoop && eIter < 16 do
        eLoop := false
        eIter := eIter + 1
        let mut newEdges : Array (IRI × Nat × Nat) := #[]
        for r in p.chars.reflexive do
          for x in nodes do
            if !edgeSet.contains (r, x, x) then newEdges := newEdges.push (r, x, x)
        for (r, t) in p.rules do
          for (u, v) in edgesByRole.getD r.1 [] do
            let x := if r.2 then v else u
            let y := if r.2 then u else v
            let (rn, a, b) := if t.2 then (t.1, y, x) else (t.1, x, y)
            if !edgeSet.contains (rn, a, b) then newEdges := newEdges.push (rn, a, b)
        for c in p.chains do
          match c.body with
          | [] =>
            for x in nodes do
              if !edgeSet.contains (c.head, x, x) then newEdges := newEdges.push (c.head, x, x)
          | r0 :: rs =>
            for (u, v) in edgesByRole.getD r0.1 [] do
              let x := if r0.2 then v else u
              let mid := if r0.2 then u else v
              for y in walkCanonTargets outAdj inAdj mid rs do
                if !edgeSet.contains (c.head, x, y) then newEdges := newEdges.push (c.head, x, y)
        for (rn, a, b) in newEdges do
          if !edgeSet.contains (rn, a, b) then
            edgeSet := edgeSet.insert (rn, a, b)
            outAdj := outAdj.insert (rn, a) (b :: outAdj.getD (rn, a) [])
            inAdj := inAdj.insert (rn, b) (a :: inAdj.getD (rn, b) [])
            edgesByRole := edgesByRole.insert rn ((a, b) :: edgesByRole.getD rn [])
            roleSources := roleSources.insert (rn, false) (a :: roleSources.getD (rn, false) [])
            roleSources := roleSources.insert (rn, true) (b :: roleSources.getD (rn, true) [])
            eLoop := true
            for body in allLabels.getD ((rn, false), a) [] do
              if !labelSet.containsAt b body then pendingLabels := pendingLabels.push (b, body)
            for body in allLabels.getD ((rn, true), b) [] do
              if !labelSet.containsAt a body then pendingLabels := pendingLabels.push (a, body)
      if !pendingLabels.isEmpty then continue
    -- 3. Deterministic GCI pass
    if labelsChanged then
      labelsChanged := false
      for ⟨(_, r, body), _, _, _⟩ in st.topAllGCIs do
        for (u, v) in edgesByRole.getD r.1 [] do
          let y := if r.2 then u else v
          if !labelSet.containsAt y body then pendingLabels := pendingLabels.push (y, body)
      for ⟨(q, n, r, _), _, _, _⟩ in st.topMaxGCIs do
        for x in roleSources.getD r [] do
          if !labelSet.containsAt x q.sup then
            let deg := (if r.2 then inAdj.getD (r.1, x) [] else outAdj.getD (r.1, x) []).length
            if deg ≥ n + 1 then pendingLabels := pendingLabels.push (x, q.sup)
      for ⟨q, _, _⟩ in st.topOtherGCIs do
        let hasSup := labelSet.lookup q.sup
        for x in nodes do
          if !hasSup x then pendingLabels := pendingLabels.push (x, q.sup)
      for (cls, cands) in classNodes do
        for ⟨q, _⟩ in st.classGCIs.getD cls [] do
          let hasSup := labelSet.lookup q.sup
          for x in cands do
            if !hasSup x then
              if isTriggeredCanon labelSet outAdj inAdj edgeSet dataByPropNode x q.sub then
                pendingLabels := pendingLabels.push (x, q.sup)
      for (r, cands) in roleSources do
        for ⟨q, _⟩ in st.roleGCIs.getD r [] do
          let hasSup := labelSet.lookup q.sup
          for x in cands do
            if !hasSup x then
              if isTriggeredCanon labelSet outAdj inAdj edgeSet dataByPropNode x q.sub then
                pendingLabels := pendingLabels.push (x, q.sup)
      for (k, cands) in nomNodes do
        for ⟨q, _⟩ in st.nomGCIs.getD k [] do
          let hasSup := labelSet.lookup q.sup
          for x in cands do
            if !hasSup x then
              if isTriggeredCanon labelSet outAdj inAdj edgeSet dataByPropNode x q.sub then
                pendingLabels := pendingLabels.push (x, q.sup)
      for (dp, cands) in dataTouchNodes do
        for ⟨q, _⟩ in st.dataGCIs.getD dp [] do
          let hasSup := labelSet.lookup q.sup
          for x in cands do
            if !hasSup x then
              if isTriggeredCanon labelSet outAdj inAdj edgeSet dataByPropNode x q.sub then
                pendingLabels := pendingLabels.push (x, q.sup)
      for ⟨q, _⟩ in st.unanchoredGCIs do
        let hasSup := labelSet.lookup q.sup
        for x in nodes do
          if !hasSup x then
            if isTriggeredCanon labelSet outAdj inAdj edgeSet dataByPropNode x q.sub then
              pendingLabels := pendingLabels.push (x, q.sup)
      for (cls, cands) in negClassNodes do
        for ⟨q, _⟩ in st.tboxBySup.getD (.lit cls true) [] do
          match q.sub with
          | .lit _ true => continue
          | _ =>
            for x in cands do
              if !labelSet.containsAt x q.sub.dual &&
                  holdsInCanonState labelSet outAdj inAdj edgeSet dataByPropNode x q.sub then
                pendingLabels := pendingLabels.push (x, q.sub.dual)
      if !pendingLabels.isEmpty then continue
    -- 3b. Inject optional soft hints (e.g. negative realization seeds) once deterministic closure settles
    if !softApplied then
      softApplied := true
      for (x, cand) in softLabels do
        if !labelSet.containsAt x cand &&
            localSafe labelSet labelsByNode outAdj inAdj edgeSet dataByPropNode x cand then
          nodeChoices := nodeChoices.insert x (cand :: nodeChoices.getD x [])
          pendingLabels := pendingLabels.push (x, cand)
      if !pendingLabels.isEmpty then continue
    -- 4. Resolve open disjunctions (unit propagation first, then at most one local-safe choice per node)
    let mut pickedDisj := false
    let mut pickedNodes : Std.HashSet Nat := {}
    for (x, a, b) in disjLabels do
      if disjKnownCanon labelSet x a || disjKnownCanon labelSet x b then continue
      if labelSet.containsAt x a.dual then
        pendingLabels := pendingLabels.push (x, b); pickedDisj := true
      else if labelSet.containsAt x b.dual then
        pendingLabels := pendingLabels.push (x, a); pickedDisj := true
      else
        let mut unitDone := false
        match a with
        | .lit clsA true =>
          if (st.disjMap.getD clsA []).any fun ⟨(other, _), _⟩ => labelSet.containsAt x (.lit other true) then
            pendingLabels := pendingLabels.push (x, b); pickedDisj := true; unitDone := true
        | _ => pure ()
        if !unitDone then
          match b with
          | .lit clsB true =>
            if (st.disjMap.getD clsB []).any fun ⟨(other, _), _⟩ => labelSet.containsAt x (.lit other true) then
              pendingLabels := pendingLabels.push (x, a); pickedDisj := true; unitDone := true
          | _ => pure ()
        if !unitDone && !pickedNodes.contains x then
          let alts := flattenDisj (.disj a b)
          let alreadySat (d : Concept) : Bool :=
            !banned.contains (x, d) &&
            match d with
            | .top => true
            | .some r body =>
              (if r.2 then inAdj.getD (r.1, x) [] else outAdj.getD (r.1, x) []).any fun y =>
                body == .top || disjKnownCanon labelSet y body
            | .min n r body =>
              n == 0 || ((if r.2 then inAdj.getD (r.1, x) [] else outAdj.getD (r.1, x) []).filter fun y =>
                body == .top || disjKnownCanon labelSet y body).length ≥ n
            | .self r true => edgeSet.contains (r.1, x, x)
            | c => labelSet.containsAt x c
          let chosen? :=
            match alts.find? (fun d => alreadySat d && localSafe labelSet labelsByNode outAdj inAdj edgeSet dataByPropNode x d) with
            | some c => some c
            | none => alts.find? (localSafe labelSet labelsByNode outAdj inAdj edgeSet dataByPropNode x)
          match chosen? with
          | some chosen =>
            pickedNodes := pickedNodes.insert x
            nodeChoices := nodeChoices.insert x (chosen :: nodeChoices.getD x [])
            pendingLabels := pendingLabels.push (x, chosen); pickedDisj := true
          | none =>
            clashed := true; clashNodes := clashNodes.insert x
    if clashed then return .error (failClash nodeChoices nodeParent clashNodes)
    if pickedDisj then continue
    -- 5. Canonical witness allocation (reusing nominal nodes for `ObjectHasValue`/`OneOf`,
    --    functional neighbors for `FunctionalObjectProperty`, and one witness per `(r, body, allLabels(r, x))`!)
    let rec extractNamedNom? : Concept → Option IRI
      | .nom (.named ind) true => some ind
      | .conj a b =>
        match extractNamedNom? a with
        | some ind => some ind
        | none => extractNamedNom? b
      | _ => none
    let findNominalTarget? (body : Concept) : Option Nat :=
      match extractNamedNom? body with
      | some ind => nomNodeMap[ind]?
      | none =>
        let alts := flattenDisj body
        if !alts.isEmpty && alts.all (fun c => (extractNamedNom? c).isSome) then
          alts.findSome? fun c => (extractNamedNom? c).bind (nomNodeMap[·]?)
        else none
    let mut addedWit := false
    for (x, r, body) in someLabels do
      let adj := if r.2 then inAdj.getD (r.1, x) [] else outAdj.getD (r.1, x) []
      if adj.any (fun y => body == .top || disjKnownCanon labelSet y body) then continue
      let mut w : Nat := 0
      let mut reuseExisting := false
      -- If `body` names an individual (`ObjectHasValue` / `ObjectOneOf`), link directly to its canonical nominal node.
      if let some wNom := findNominalTarget? body then
        w := wNom; reuseExisting := true
      -- Otherwise if `r` has a functional superproperty `fs` and `x` already has an `fs`-neighbor `y`,
      -- reuse `y` (adding `body` and edge `r`) rather than violating `≤1 fs`.
      if !reuseExisting && funcRoles.contains r then
        for fs in funcSuper.getD r [] do
          let fAdj := if fs.2 then inAdj.getD (fs.1, x) [] else outAdj.getD (fs.1, x) []
          if let some y := fAdj.head? then
            w := y; reuseExisting := true; break
      if reuseExisting then
        pendingLabels := pendingLabels.push (w, body)
      else
        let needFresh := invFuncRoles.contains r
        let wKey := (r, body, (allLabels.getD (r, x) []).eraseDups)
        if !needFresh then
          match canonWit1[wKey]? with
          | some w1 =>
            let asymBad := irreflAsym.contains r.1 &&
              (w1 == x || (if r.2 then edgeSet.contains (r.1, x, w1) else edgeSet.contains (r.1, w1, x)))
            if !asymBad then
              w := w1
            else
              match canonWit2[wKey]? with
              | some w2 => w := w2
              | none =>
                if nodes.size ≥ origNodes + maxNewNodes then return .error []
                w := nextNode; nextNode := nextNode + 1
                nodes := nodes.push w; nodeSet := nodeSet.insert w
                nodeParent := nodeParent.insert w x
                canonWit2 := canonWit2.insert wKey w
                pendingLabels := pendingLabels.push (w, body)
          | none =>
            if nodes.size ≥ origNodes + maxNewNodes then return .error []
            w := nextNode; nextNode := nextNode + 1
            nodes := nodes.push w; nodeSet := nodeSet.insert w
            nodeParent := nodeParent.insert w x
            canonWit1 := canonWit1.insert wKey w
            pendingLabels := pendingLabels.push (w, body)
        else
          if nodes.size ≥ origNodes + maxNewNodes then return .error []
          w := nextNode; nextNode := nextNode + 1
          nodes := nodes.push w; nodeSet := nodeSet.insert w
          nodeParent := nodeParent.insert w x
          pendingLabels := pendingLabels.push (w, body)
      let (rn, a, b) := if r.2 then (r.1, w, x) else (r.1, x, w)
      if !edgeSet.contains (rn, a, b) then
        edgeSet := edgeSet.insert (rn, a, b)
        outAdj := outAdj.insert (rn, a) (b :: outAdj.getD (rn, a) [])
        inAdj := inAdj.insert (rn, b) (a :: inAdj.getD (rn, b) [])
        edgesByRole := edgesByRole.insert rn ((a, b) :: edgesByRole.getD rn [])
        roleSources := roleSources.insert (rn, false) (a :: roleSources.getD (rn, false) [])
        roleSources := roleSources.insert (rn, true) (b :: roleSources.getD (rn, true) [])
        edgesChanged := true
        addedWit := true
        for bd in allLabels.getD ((rn, false), a) [] do
          if !labelSet.containsAt b bd then pendingLabels := pendingLabels.push (b, bd)
        for bd in allLabels.getD ((rn, true), b) [] do
          if !labelSet.containsAt a bd then pendingLabels := pendingLabels.push (a, bd)
    for (x, need, r, body) in minLabels do
      let adj := if r.2 then inAdj.getD (r.1, x) [] else outAdj.getD (r.1, x) []
      let haveCount := (adj.filter (fun y => body == .top || disjKnownCanon labelSet y body)).length
      if haveCount ≥ need then continue
      for _ in [:need - haveCount] do
        let mut w : Nat := 0
        let mut reuseExisting := false
        if need == 1 then
          if let some wNom := findNominalTarget? body then
            w := wNom; reuseExisting := true
        if !reuseExisting && need == 1 && funcRoles.contains r then
          for fs in funcSuper.getD r [] do
            let fAdj := if fs.2 then inAdj.getD (fs.1, x) [] else outAdj.getD (fs.1, x) []
            if let some y := fAdj.head? then
              w := y; reuseExisting := true; break
        if !reuseExisting then
          if nodes.size ≥ origNodes + maxNewNodes then return .error []
          w := nextNode; nextNode := nextNode + 1
          nodes := nodes.push w; nodeSet := nodeSet.insert w
          nodeParent := nodeParent.insert w x
        pendingLabels := pendingLabels.push (w, body)
        let (rn, a, b) := if r.2 then (r.1, w, x) else (r.1, x, w)
        if !edgeSet.contains (rn, a, b) then
          edgeSet := edgeSet.insert (rn, a, b)
          outAdj := outAdj.insert (rn, a) (b :: outAdj.getD (rn, a) [])
          inAdj := inAdj.insert (rn, b) (a :: inAdj.getD (rn, b) [])
          edgesByRole := edgesByRole.insert rn ((a, b) :: edgesByRole.getD rn [])
          roleSources := roleSources.insert (rn, false) (a :: roleSources.getD (rn, false) [])
          roleSources := roleSources.insert (rn, true) (b :: roleSources.getD (rn, true) [])
          edgesChanged := true
          addedWit := true
          for bd in allLabels.getD ((rn, false), a) [] do
            if !labelSet.containsAt b bd then pendingLabels := pendingLabels.push (b, bd)
          for bd in allLabels.getD ((rn, true), b) [] do
            if !labelSet.containsAt a bd then pendingLabels := pendingLabels.push (a, bd)
    if !addedWit && pendingLabels.isEmpty && !edgesChanged && !labelsChanged then
      let mut addedNegGCI := false
      for q in negLHSGCIs do
        for x in nodes do
          let disjC := Concept.disj q.sup q.sub.dual
          if !labelSet.containsAt x q.sup && !labelSet.containsAt x disjC &&
              holdsInCanonState labelSet outAdj inAdj edgeSet dataByPropNode x q.sub &&
              !holdsInCanonState labelSet outAdj inAdj edgeSet dataByPropNode x q.sup then
            pendingLabels := pendingLabels.push (x, disjC)
            addedNegGCI := true
      if !addedNegGCI then
        break
  if clashed || !pendingLabels.isEmpty then return .error (failClash nodeChoices nodeParent clashNodes)
  -- Propagate DataPropertyRange constraints to any node touching dp before completeDataEdges
  for (dp, dr) in p.dataRanges do
    for x in dataTouchNodes.getD dp [] do
      if !dataConstraintSet.contains (x, dp, dr) then
        dataConstraintSet := dataConstraintSet.insert (x, dp, dr)
        dataConstraints := (x, dp, dr) :: dataConstraints
  -- Convert canonical state to SROIQDModel and verify with kernel-verified `checkModel`!
  let nodeList := nodes.toList
  if nodeList.isEmpty then return .error []
  let additional := nodeList.length - 1
  let mut nodeIdxMap : Std.HashMap Nat (Fin (additional + 1)) := {}
  let mut k := 0
  for a in nodeList do
    if h : k < additional + 1 then
      nodeIdxMap := nodeIdxMap.insert a ⟨k, h⟩
    k := k + 1
  let index := fun a => nodeIdxMap[a]?
  let mut atoms : List (IRI × Fin (additional + 1)) := []
  for (cls, xs) in classNodes do
    for x in xs do
      if let some wx := index x then
        atoms := (cls, wx) :: atoms
  let mut edgesList : List (IRI × Fin (additional + 1) × Fin (additional + 1)) := []
  for (rn, pairs) in edgesByRole do
    for (a, b) in pairs do
      if let some wa := index a then
        if let some wb := index b then
          edgesList := (rn, wa, wb) :: edgesList
  let mut allLabelList : List (Nat × Concept) := []
  for (x, cs) in labelsByNode do
    for c in cs do
      match c with
      | .dataSome .. | .dataMin .. => allLabelList := (x, c) :: allLabelList
      | _ => pure ()
  let sCanon : Branch := {
    labels := allLabelList
    edges := []
    negEdges := []
    unequal := []
    expanded := []
    noms := s.noms
    anons := s.anons
    dataEdges := dataEdges
    negDataEdges := negDataEdges
    dataConstraints := dataConstraints
  }
  let g : Graph := ⟨additional, atoms, edgesList⟩
  let m : SROIQDModel :=
    ⟨g,
     s.noms.filterMap fun (a, n) => (index n).map (a, ·),
     s.anons.filterMap fun (a, n) => (index n).map (a, ·),
     completeDataEdges p sCanon index⟩
  if h : checkModel p m = true then return .ok ⟨m, h⟩ else return .error []

/-- Untrusted canonical-witness-reuse finite model proposer (anywhere blocking by `(r, body, allLabels)`
    with conflict-driven disjunction choice restarts). Every returned model is verified by
    `checkModel p m` (`checkModel_sound`) before acceptance. -/
private def tryCanonicalModel (p : Problem) (st : StaticIndex p) (s : Branch)
    (softLabels : List (Nat × Concept) := []) :
    Option {m : SROIQDModel // checkModel p m = true} := Id.run do
  let ancestors := buildClassAncestors p
  let maxAttempts := if softLabels.isEmpty then 6 else 12
  let mut banned : Std.HashSet (Nat × Concept) := {}
  for _attempt in [:maxAttempts] do
    match tryCanonicalModelAttempt p st ancestors s banned softLabels with
    | .ok m => return some m
    | .error newBans =>
      if newBans.isEmpty then return none
      let mut addedAny := false
      for b in newBans do
        if !banned.contains b then
          banned := banned.insert b
          addedAny := true
      if !addedAny then return none
  return none

/-- Try a checked model of `p` with a separate seed world for each requested concept.
    The seeds guide model construction. Callers can harvest the classes and
    counterexamples actually present in the checked model. -/
def proposeSeededCanonicalModel (p : Problem) (concepts : List Concept) :
    Option {m : SROIQDModel // checkModel p m = true} := do
  let s ← initial p
  let firstSeed := 1 + s.noms.length + s.anons.length
  let seeds := (concepts.zipIdx firstSeed).map fun (c, x) => (x, c)
  tryCanonicalModel p (buildStaticIndex p) { s with labels := s.labels ++ seeds }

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
private structure FastModel (m : SROIQDModel) where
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

private def probe (p : Problem) (maxNodes : Nat) (searchModels : Bool)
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

theorem checkEvidence_sound {p : Problem} {maxNodes : Nat} {e : Evidence}
    (h : checkEvidence p maxNodes e = true) : evidenceClaim p e := by
  cases e with
  | model m => exact checkModel_sound h
  | refutation depth succFirst =>
    simp only [checkEvidence] at h
    cases hi : initial p with
    | none => simp [hi] at h
    | some s =>
      simp only [hi] at h
      split at h
      · exact fun hp => ‹¬ s.Sat p› (initial_sat hi hp)
      · exact fun hp => checkClosed_sound h (initial_sat hi hp)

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

theorem checkConsistency_sound {p : Problem} {maxNodes : Nat} {e : Evidence}
    (h : checkConsistency p maxNodes e = true) :
    (∀ r ∈ p.simpleRoles, RoleChains.SimpleRoles.Simple p.rules p.chains r) ∧
      if e.isModel then Satisfiable datatypeMap p.toOntology
      else ¬ Satisfiable datatypeMap p.toOntology := by
  simp only [checkConsistency, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hsim, hroot⟩, hev⟩
  refine ⟨Problem.checkSimple_iff.mp hsim, ?_⟩
  have hc := checkEvidence_sound hev
  rw [satisfiable_iff_sat p hroot]
  exact hc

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

private theorem models_withRoot {i : Interpretation datatypeMap} {p : Problem} {r : Concept}
    (h : p.Models i) : ({ p with root := r } : Problem).Models i :=
  ⟨h.tbox, h.rules, h.chains, h.reflexive, h.irreflexive, h.asymmetric, h.disjoint,
   h.subData, h.disjointData, h.funcData, h.dataRanges, h.keys, h.classAssertions,
   h.objAssertions, h.negObjAssertions, h.sameInds, h.diffInds, h.dataAssertions,
   h.negDataAssertions⟩

private theorem models_of_withRoot {i : Interpretation datatypeMap} {p : Problem} {r : Concept}
    (h : ({ p with root := r } : Problem).Models i) : p.Models i :=
  ⟨h.tbox, h.rules, h.chains, h.reflexive, h.irreflexive, h.asymmetric, h.disjoint,
   h.subData, h.disjointData, h.funcData, h.dataRanges, h.keys, h.classAssertions,
   h.objAssertions, h.negObjAssertions, h.sameInds, h.diffInds, h.dataAssertions,
   h.negDataAssertions⟩

theorem entails_subClass_iff (p : Problem) (q : Inclusion)
    (hsubNo : q.sub.hasNoAnon = true) (hsupNo : q.sup.hasNoAnon = true) :
    Entails datatypeMap p.toOntology [.subClassOf q.sub.toClassExpr q.sup.toClassExpr] ↔
      ¬ (counterProblem p q).Sat := by
  constructor
  · rintro h ⟨i, hm, x, hsub, hnd⟩
    have hi : models i p.toOntology :=
      satisfies_models ((satisfies_toOntology_iff i p).mpr (models_of_withRoot hm))
    obtain ⟨assign, ha⟩ := h i hi
    have hax := ha _ (List.mem_singleton_self _)
    have hax' : axiomHolds i (.subClassOf q.sub.toClassExpr q.sup.toClassExpr) := by
      intro y hy
      rw [toClassExpr_iff] at hy ⊢
      exact (holds_withAnonymous_of_noAnon i assign y q.sup hsupNo).mp
        ((toClassExpr_iff (i.withAnonymous assign) y q.sup).mp
          (hax y ((toClassExpr_iff (i.withAnonymous assign) y q.sub).mpr
            ((holds_withAnonymous_of_noAnon i assign y q.sub hsubNo).mpr hy))))
    have hsup := (toClassExpr_iff i x q.sup).mp (hax' x ((toClassExpr_iff i x q.sub).mpr hsub))
    exact (holds_dual i x q.sup).mp hnd hsup
  · intro hno i ⟨assign, hsat⟩
    let j := i.withAnonymous assign
    have hm : p.Models j := (satisfies_toOntology_iff j p).mp hsat
    refine ⟨assign, fun a ha => ?_⟩
    rw [List.mem_singleton.mp ha]
    intro x hx
    apply Classical.byContradiction
    intro hn
    exact hno ⟨j, models_withRoot hm, x, (toClassExpr_iff j x q.sub).mp hx,
      (holds_dual j x q.sup).mpr fun hs => hn ((toClassExpr_iff j x q.sup).mpr hs)⟩

theorem checkInclusion_sound {p : Problem} {q : Inclusion} {maxNodes : Nat} {e : InclusionEvidence}
    (h : checkInclusion p q maxNodes e = true) :
    verdictClaim p q e.verdict := by
  rcases e with ⟨a, b⟩
  simp only [checkInclusion, Bool.and_eq_true] at h
  have hsubNo := h.1.1.1.1
  have hsupNo := h.1.1.1.2
  have ha := checkEvidence_sound h.1.2
  have hb := checkEvidence_sound h.2
  have he := entails_subClass_iff p q hsubNo hsupNo
  have hqsat : Satisfiable datatypeMap (inclusionProblem p q).toOntology ↔ (inclusionProblem p q).Sat :=
    satisfiable_iff_sat (inclusionProblem p q) rfl
  cases hca : a.isModel <;> cases hcb : b.isModel <;>
    simp only [evidenceClaim, hca, hcb, Bool.false_eq_true, ↓reduceIte] at ha hb <;>
    simp only [InclusionEvidence.verdict, hca, hcb, verdictClaim]
  · intro ⟨i, assign, hsat⟩
    let j := i.withAnonymous assign
    have hm := (satisfies_toOntology_iff j p).mp hsat
    obtain ⟨x⟩ := j.objectNonempty
    apply hb
    refine ⟨j, ⟨?_, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
      hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
      hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
      hm.negDataAssertions⟩, x, trivial⟩
    intro ax hax y hy
    rcases List.mem_cons.mp hax with hEq | hax
    · rw [hEq] at hy ⊢
      apply Classical.byContradiction
      intro hneg
      exact ha ⟨j, models_withRoot hm, y, hy, (holds_dual j y q.sup).mpr hneg⟩
    · exact hm.tbox ax hax y hy
  · obtain ⟨i, hm, _, _⟩ := hb
    have hm' : p.Models i := ⟨fun ax hax => hm.tbox ax (List.mem_cons_of_mem _ hax),
      hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
      hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
      hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
      hm.negDataAssertions⟩
    exact ⟨⟨i, satisfies_models ((satisfies_toOntology_iff i p).mpr hm')⟩, he.mpr ha⟩
  · obtain ⟨i, hm, _⟩ := ha
    exact ⟨⟨i, satisfies_models ((satisfies_toOntology_iff i p).mpr (models_of_withRoot hm))⟩,
      fun hp => hb (hqsat.mp hp)⟩
  · exact ⟨fun hent => he.mp hent ha, hqsat.mpr hb⟩


end Sabrina.OWL2.SROIQD
