import Sabrina.Calculi.Tableau.SROIQD.Model

/-! Tableau branch state, nominal/anonymous/ABox initialization, node allocation,
    and equality merging with soundness proofs for unified SROIQ(D). -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole)
open Sabrina.OWL2.Datatypes (Value datatypeMap decodeLiteral)

structure Branch where
  labels : List (Nat × Concept)
  edges : List (IRI × Nat × Nat) := []
  negEdges : List (IRI × Nat × Nat) := []
  unequal : List (Nat × Nat) := []
  expanded : List (Nat × Concept) := []
  noms : List (IRI × Nat) := []
  anons : List ((String × String) × Nat) := []
  dataEdges : List (IRI × Nat × Value) := []
  negDataEdges : List (IRI × Nat × Value) := []
  dataConstraints : List (Nat × IRI × DataRange) := []
  deriving Repr

structure Branch.Realizes (s : Branch) (i : Interpretation datatypeMap)
    (env : Nat → i.Object) : Prop where
  labels : ∀ x c, (x, c) ∈ s.labels → holds i (env x) c
  edges : ∀ r x y, (r, x, y) ∈ s.edges → i.objectProperties r (env x) (env y)
  negEdges : ∀ r x y, (r, x, y) ∈ s.negEdges → ¬ i.objectProperties r (env x) (env y)
  unequal : ∀ x y, (x, y) ∈ s.unequal → env x ≠ env y
  noms : ∀ a x, (a, x) ∈ s.noms → env x = i.individuals (.named a)
  anons : ∀ k x, (k, x) ∈ s.anons → env x = i.individuals (.anonymous k.1 k.2)
  dataEdges : ∀ dp x v, (dp, x, v) ∈ s.dataEdges → i.dataProperties dp (env x) (i.embedValue v)
  negDataEdges : ∀ dp x v, (dp, x, v) ∈ s.negDataEdges → ¬ i.dataProperties dp (env x) (i.embedValue v)
  dataConstraints : ∀ x dp d, (x, dp, d) ∈ s.dataConstraints →
    ∀ y, i.dataProperties dp (env x) y → dataHolds i y d

def Branch.Sat (p : Problem) (s : Branch) : Prop :=
  ∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ env, s.Realizes i env

def lookupInd (ns : List (IRI × Nat)) (as : List ((String × String) × Nat)) :
    Individual → Option Nat
  | .named a => ns.lookup a
  | .anonymous doc lid => as.lookup (doc, lid)

/-- Initialize root node `0` for `p.root`, dedicated nominal roots `1..k` for
    named individuals, dedicated anonymous roots `k+1..k+m` for anonymous
    individuals, and all ABox assertions. -/
def initial (p : Problem) : Option Branch :=
  let ns := p.nominals.zipIdx 1
  let as := p.anons.zipIdx (1 + p.nominals.length)
  let lu := lookupInd ns as
  (p.classAssertions.mapM fun ac => (lu ac.1).map (·, ac.2)).bind fun caLabels =>
  (p.sameInds.mapM fun ab => (lu ab.1).map (·, Concept.nom ab.2 true)).bind fun sameLabels =>
  (p.objAssertions.mapM fun rab => (lu rab.2.1).bind fun ka => (lu rab.2.2).map fun kb => (rab.1, ka, kb)).bind fun objEdges =>
  (p.negObjAssertions.mapM fun rab => (lu rab.2.1).bind fun ka => (lu rab.2.2).map fun kb => (rab.1, ka, kb)).bind fun negObjEdges =>
  (p.diffInds.mapM fun ab => (lu ab.1).bind fun ka => (lu ab.2).map fun kb => (ka, kb)).bind fun diffPairs =>
  (p.dataAssertions.mapM fun ral => (lu ral.2.1).bind fun ka => (decodeLiteral ral.2.2).map fun v => (ral.1, ka, v)).bind fun dEdges =>
  (p.negDataAssertions.mapM fun ral => (lu ral.2.1).bind fun ka => (decodeLiteral ral.2.2).map fun v => (ral.1, ka, v)).map fun negDEdges =>
  { labels := (0, p.root) ::
      ns.map (fun (a, k) => (k, .nom (.named a) true)) ++
      as.map (fun (a, k) => (k, .nom (.anonymous a.1 a.2) true)) ++
      caLabels ++ sameLabels
    edges := objEdges
    negEdges := negObjEdges
    unequal := diffPairs
    expanded := []
    noms := ns
    anons := as
    dataEdges := dEdges
    negDataEdges := negDEdges
    dataConstraints := [] }

def Branch.support (s : Branch) : List Nat :=
  s.labels.map Prod.fst ++
  s.edges.flatMap (fun (_, x, y) => [x, y]) ++
  s.negEdges.flatMap (fun (_, x, y) => [x, y]) ++
  s.unequal.flatMap (fun (x, y) => [x, y]) ++
  s.noms.map Prod.snd ++
  s.anons.map Prod.snd ++
  s.dataEdges.map (fun (_, x, _) => x) ++
  s.negDataEdges.map (fun (_, x, _) => x) ++
  s.dataConstraints.map (fun (x, _, _) => x)

def Branch.fresh (s : Branch) : Nat := s.support.foldr max 0 + 1

def Branch.nodes (s : Branch) : List Nat :=
  (List.range s.fresh).filter s.support.contains

def Branch.known (s : Branch) (x : Nat) (c : Concept) : Bool :=
  match c with
  | .top => true
  | _ => s.labels.contains (x, c)

def Branch.add (s : Branch) (x : Nat) (c : Concept) : Branch :=
  if s.known x c then s else { s with labels := (x, c) :: s.labels }

def Branch.edge (s : Branch) (r : OrientedRole) (x y : Nat) : Bool :=
  if r.2 then s.edges.contains (r.1, y, x) else s.edges.contains (r.1, x, y)

def Branch.addEdge (s : Branch) (r : IRI) (x y : Nat) : Branch :=
  if s.edges.contains (r, x, y) then s else { s with edges := (r, x, y) :: s.edges }

def Branch.addOriented (s : Branch) (r : OrientedRole) (x y : Nat) : Branch :=
  if r.2 then s.addEdge r.1 y x else s.addEdge r.1 x y

def Branch.addDataEdge (s : Branch) (dp : IRI) (x : Nat) (v : Value) : Branch :=
  if s.dataEdges.contains (dp, x, v) then s
  else { s with dataEdges := (dp, x, v) :: s.dataEdges }

def Branch.addNegDataEdge (s : Branch) (dp : IRI) (x : Nat) (v : Value) : Branch :=
  if s.negDataEdges.contains (dp, x, v) then s
  else { s with negDataEdges := (dp, x, v) :: s.negDataEdges }

def Branch.addDataConstraint (s : Branch) (x : Nat) (dp : IRI) (d : DataRange) : Branch :=
  if s.dataConstraints.contains (x, dp, d) then s
  else { s with dataConstraints := (x, dp, d) :: s.dataConstraints }

def Branch.targets (s : Branch) (x : Nat) : List OrientedRole → List Nat
  | [] => [x]
  | r :: rs => (s.edges.filterMap fun (name, a, b) =>
      let source := if r.2 then b else a
      let target := if r.2 then a else b
      if name == r.1 && source == x then some target else none).flatMap
      fun y => s.targets y rs

def retarget (keep drop n : Nat) : Nat := if n = drop then keep else n

private def eraseBranchDupsFast {α β : Type} [BEq α] [LawfulBEq α]
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (key : α → β) (xs : List α) : List α :=
  go xs {} []
where
  go : List α → Std.HashMap β (List α) → List α → List α
    | [], _, kept => kept.reverse
    | a :: rest, seen, kept =>
      let bucket := seen.getD (key a) []
      if bucket.contains a then go rest seen kept
      else go rest (seen.insert (key a) (a :: bucket)) (a :: kept)

private def eraseBranchDups {α β : Type} [BEq α] [LawfulBEq α]
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (_key : α → β) (xs : List α) : List α := xs.eraseDups

/-- Bucket the equality checks while preserving the first occurrence and list order. -/
@[csimp] private theorem eraseBranchDups_eq : @eraseBranchDups = @eraseBranchDupsFast := by
  funext α β _ _ _ _ _ _ key xs
  have sameLoop (todo : List α) (seen : Std.HashMap β (List α)) (kept : List α)
      (h : ∀ a, a ∈ seen.getD (key a) [] ↔ a ∈ kept) :
      eraseBranchDupsFast.go key todo seen kept = List.eraseDupsBy.loop (· == ·) todo kept := by
    induction todo generalizing seen kept with
    | nil => rfl
    | cons a rest ih =>
      have hc : (seen.getD (key a) []).contains a = kept.any (a == ·) := by
        apply Bool.eq_iff_iff.mpr
        simpa [List.contains_iff_mem, List.any_eq_true, beq_iff_eq] using h a
      simp only [eraseBranchDupsFast.go, List.eraseDupsBy.loop, hc]
      cases kept.any (a == ·)
      · apply ih
        intro b
        simp only [Std.HashMap.getD_insert, beq_iff_eq]
        by_cases hk : key a = key b
        · simp [hk, h b]
        · have hab : b ≠ a := fun e => hk (congrArg key e.symm)
          simp [hk, hab, h b]
      · exact ih _ _ h
  exact (sameLoop xs {} [] (by simp)).symm

/-- Move every node `x` to `move x`, preserving all object labels, object edges,
    negative object edges, inequalities, nominal/anonymous bindings, data edges,
    negative data edges, and data constraints. -/
def Branch.rename (s : Branch) (move : Nat → Nat) : Branch :=
  { labels := eraseBranchDups Prod.fst (s.labels.map fun (x, c) => (move x, c))
    edges := eraseBranchDups id (s.edges.map fun (r, x, y) => (r, move x, move y))
    negEdges := eraseBranchDups id (s.negEdges.map fun (r, x, y) => (r, move x, move y))
    unequal := eraseBranchDups id (s.unequal.map fun (x, y) => (move x, move y))
    expanded := eraseBranchDups Prod.fst (s.expanded.map fun (x, c) => (move x, c))
    noms := eraseBranchDups id (s.noms.map fun (a, x) => (a, move x))
    anons := eraseBranchDups id (s.anons.map fun (k, x) => (k, move x))
    dataEdges := eraseBranchDups (fun (dp, x, _) => (dp, x)) (s.dataEdges.map fun (dp, x, v) => (dp, move x, v))
    negDataEdges := eraseBranchDups (fun (dp, x, _) => (dp, x)) (s.negDataEdges.map fun (dp, x, v) => (dp, move x, v))
    dataConstraints := eraseBranchDups (fun (x, dp, _) => (x, dp)) (s.dataConstraints.map fun (x, dp, d) => (move x, dp, d)) }

/-- Merge `drop` into `keep`. -/
def Branch.merge (s : Branch) (keep drop : Nat) : Branch :=
  s.rename (retarget keep drop)

def distinctPairs (xs : List Nat) : List (Nat × Nat) :=
  xs.flatMap fun a => xs.filterMap fun b => if a == b then none else some (a, b)

def Branch.allocate (s : Branch) (x : Nat) (r : OrientedRole) (body mark : Concept) (count : Nat)
    (distinct : Bool) : Branch :=
  let start := s.fresh
  let freshNodes := (List.range count).map (start + ·)
  { s with
    labels := freshNodes.map (·, body) ++ s.labels
    edges := freshNodes.map (fun y => if r.2 then (r.1, y, x) else (r.1, x, y)) ++ s.edges
    unequal := (if distinct then distinctPairs freshNodes else []) ++ s.unequal
    expanded := (x, mark) :: s.expanded }

def assignFresh {α : Type} (base : Nat → α) (start : Nat) (values : List α)
    (n : Nat) : α :=
  if h : start ≤ n ∧ n - start < values.length then values[n - start]'h.2 else base n

def Branch.allocateManySome (s : Branch) (items : List (Nat × OrientedRole × Concept)) : Branch :=
  let start := s.fresh
  let indexed := items.zipIdx start
  let newLabels := indexed.map fun ((_, _, body), y) => (y, body)
  let newEdges := indexed.map fun ((x, r, _), y) => if r.2 then (r.1, y, x) else (r.1, x, y)
  let newExpanded := items.map fun (x, r, body) => (x, .some r body)
  { s with
    labels := newLabels ++ s.labels
    edges := newEdges ++ s.edges
    expanded := newExpanded ++ s.expanded }

end Sabrina.OWL2.SROIQD
