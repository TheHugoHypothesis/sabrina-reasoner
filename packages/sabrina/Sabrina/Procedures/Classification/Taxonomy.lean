import Sabrina.Calculi.Saturation.CompactTaxonomy

/-! # The printed classification answer

The classifiers prove the consistency verdict, the unsatisfiable classes and the subsumption pairs
(`HierarchyCorrect`, `HierarchyCorrectR`). `ClassHierarchy.answer` derives everything else a
classification prints from those pairs: the class list, the equivalence groups, the direct parents
and the subsumption count. `answer_correct` proves all of it exact and duplicate-free, for any
entailment relation, so it covers rule-free and rule-aware classification. No engine computes
these fields itself. -/

namespace Sabrina.OWL2.Classification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.ParallelEL

/-! ### 1. The answer -/

def iriSet (xs : List IRI) : Std.HashSet IRI :=
  xs.foldl (fun s x => s.insert x) {}

/-- The subsumption pairs with a satisfiable subclass: the ones a classification prints. An unsatisfiable
    class is below every class, so with many of them the full list would be quadratic. -/
def ClassHierarchy.satSubsumptions (h : ClassHierarchy) : List (IRI × IRI) :=
  let unsat := iriSet h.unsatisfiable
  (if h.bots.all unsat.contains then h.pairs else h.subsumptions).filter fun p => !unsat.contains p.1

/-- Classes `c` with a pair `(c, c)`: every classified class has one. -/
def selfClasses (subs : List (IRI × IRI)) : Std.HashSet IRI :=
  subs.foldl (fun s p => if p.1 == p.2 then s.insert p.1 else s) {}

/-- The classes `c` with `(c, c)` among the subsumptions of `h`. -/
def ownClasses (h : ClassHierarchy) : Std.HashSet IRI :=
  let all := iriSet h.classes
  h.bots.foldl (fun s c => if all.contains c then s.insert c else s) (selfClasses h.pairs)

/-- The classified classes: the listed ones, checked against the pairs. -/
def answerClasses (h : ClassHierarchy) : List IRI :=
  let own := ownClasses h
  let listed := dedupIRIs h.classes
  let listedSet := iriSet listed
  if listed.all own.contains && own.toList.all listedSet.contains then listed else own.toList

def indexOf (S : Array IRI) : Std.HashMap IRI Nat :=
  (List.range S.size).foldl (fun m i => m.insert (S.getD i thing) i) {}

/-- Add one pair to the row of its subclass. Pairs come grouped by subclass, so the index of the
    last one is kept. -/
def rowStep (idx : Std.HashMap IRI Nat) (st : IRI × Option Nat × Array (Array Nat))
    (p : IRI × IRI) : IRI × Option Nat × Array (Array Nat) :=
  match st with
  | (cur, id, rows) =>
    match (if cur == p.1 then id else idx[p.1]?) with
    | none => (p.1, none, rows)
    | some i =>
      match idx[p.2]? with
      | none => (p.1, some i, rows)
      | some j => (p.1, some i, rows.modify i (·.push j))

def rawRows (idx : Std.HashMap IRI Nat) (n : Nat) (subs : List (IRI × IRI)) :
    Array (Array Nat) :=
  (subs.foldl (rowStep idx) (thing, idx[thing]?, Array.replicate n #[])).2.2

def natSet (xs : Array Nat) : Std.HashSet Nat :=
  xs.foldl (fun s x => s.insert x) {}

/-- The compact taxonomy of the satisfiable classes `S` under the pairs `subs`. -/
def compactOf (S : Array IRI) (subs : List (IRI × IRI)) (numWorkers : Nat) :
    CompactELHierarchy :=
  let idx := indexOf S
  let raw := rawRows idx S.size subs
  let sets := mapRangePar S.size (fun i => natSet (raw.getD i #[])) numWorkers
  taxonomyOf S #[] (fun _ => false) (fun i => (sets.getD i {}).toArray)
    (fun i j => (sets.getD i {}).contains j) numWorkers

/-- A classification as printed: the hierarchy with every field filled, and the number of
    subsumption pairs with a satisfiable subclass. -/
structure ClassAnswer where
  hier : ClassHierarchy
  subsumptionCount : Nat

/-- The printed answer of a decided hierarchy. `NC` lists the classes of an inconsistent
    ontology; it is not evaluated otherwise. -/
def ClassHierarchy.answer (h : ClassHierarchy) (NC : Unit → List IRI) (numWorkers : Nat := 8) :
    ClassAnswer :=
  if h.consistent then
    let classes := answerClasses h
    let unsat := iriSet h.unsatisfiable
    let S := (classes.filter fun c => !unsat.contains c).toArray
    -- The pairs left out belong to unsatisfiable classes, which are not in `S`.
    let ch := compactOf S (if h.bots.all unsat.contains then h.pairs else h.subsumptions) numWorkers
    let names := fun (row : Array Nat) => row.toList.map (S.getD · thing)
    { hier :=
        { consistent := true
          classes := classes
          unsatisfiable := classes.filter fun c => unsat.contains c
          pairs := if classes == h.classes then h.pairs else h.subsumptions
          bots := if classes == h.classes then h.bots else []
          equivalences := ch.equivalences.toList.map names
          directParents := (List.range S.size).map fun i =>
            let ps := names (ch.directParents.getD i #[])
            (S.getD i thing, if ps.isEmpty then [thing] else ps) }
      subsumptionCount := ch.subsumptionCount }
  else
    let classes := dedupIRIs (NC ())
    { hier :=
        { consistent := false, classes := classes, unsatisfiable := classes, pairs := []
          equivalences := [], directParents := [] }
      subsumptionCount := 0 }

/-! ### 2. The specification -/

/-- `p` is a strict superclass of `c` in `NC` with no class of `NC` strictly between them. -/
def DirectSuper (NC : List IRI) (Sub : IRI → IRI → Prop) (c p : IRI) : Prop :=
  p ∈ NC ∧ Sub c p ∧ ¬ Sub p c ∧ ¬ ∃ m, m ∈ NC ∧ Sub c m ∧ ¬ Sub m c ∧ Sub m p ∧ ¬ Sub p m

/-- Every field of a consistent classification of `NC` is exact and duplicate-free: `Bot` are the
    unsatisfiable classes and `Sub` is subsumption. -/
structure AnswerExact (NC : List IRI) (Bot : IRI → Prop) (Sub : IRI → IRI → Prop)
    (a : ClassAnswer) : Prop where
  classes : ∀ c, c ∈ a.hier.classes ↔ c ∈ NC
  classesNodup : a.hier.classes.Nodup
  unsat : ∀ c, c ∈ a.hier.unsatisfiable ↔ c ∈ NC ∧ Bot c
  unsatNodup : a.hier.unsatisfiable.Nodup
  sub : ∀ c d, (c, d) ∈ a.hier.subsumptions ↔ c ∈ NC ∧ d ∈ NC ∧ Sub c d
  /-- The printed pairs are the ones with a satisfiable subclass. -/
  satSub : ∀ c d, (c, d) ∈ a.hier.satSubsumptions ↔ c ∈ NC ∧ ¬ Bot c ∧ d ∈ NC ∧ Sub c d
  /-- The printed count is the number of pairs with a satisfiable subclass. -/
  count : ∃ pairs : List (IRI × IRI), pairs.Nodup ∧
    (∀ c d, (c, d) ∈ pairs ↔ c ∈ NC ∧ ¬ Bot c ∧ d ∈ NC ∧ Sub c d) ∧
    a.subsumptionCount = pairs.length
  /-- One direct-parent row for each satisfiable class. -/
  parentKeys : ∀ c, c ∈ a.hier.directParents.map Prod.fst ↔ c ∈ NC ∧ ¬ Bot c
  parentKeysNodup : (a.hier.directParents.map Prod.fst).Nodup
  /-- A row lists exactly the direct superclasses, or `owl:Thing` when there are none. -/
  parent : ∀ c ps, (c, ps) ∈ a.hier.directParents → ps.Nodup ∧
    ((∃ p, DirectSuper NC Sub c p) ∧ (∀ p, p ∈ ps ↔ DirectSuper NC Sub c p) ∨
      (¬ ∃ p, DirectSuper NC Sub c p) ∧ ps = [thing])
  /-- Each group is the equivalence class of a satisfiable class. -/
  group : ∀ g ∈ a.hier.equivalences, g.Nodup ∧ ∃ c, c ∈ NC ∧ ¬ Bot c ∧
    ∀ d, d ∈ g ↔ d ∈ NC ∧ Sub c d ∧ Sub d c
  /-- Every satisfiable class is in a group. -/
  covered : ∀ c, c ∈ NC → ¬ Bot c → ∃ g ∈ a.hier.equivalences, c ∈ g
  /-- No class is in two groups. -/
  disjoint : a.hier.equivalences.Pairwise fun g g' => ∀ c, c ∈ g → c ∉ g'

/-- What a printed classification of `NC` has to satisfy, for consistency `Sat`. -/
def AnswerCorrect (Sat : Prop) (NC : List IRI) (Bot : IRI → Prop) (Sub : IRI → IRI → Prop)
    (a : ClassAnswer) : Prop :=
  (a.hier.consistent = false → ¬ Sat ∧ (∀ c, c ∈ a.hier.classes ↔ c ∈ NC) ∧
    a.hier.classes.Nodup ∧ a.hier.unsatisfiable = a.hier.classes ∧ a.hier.subsumptions = [] ∧
    a.hier.satSubsumptions = [] ∧
    a.hier.equivalences = [] ∧ a.hier.directParents = [] ∧ a.subsumptionCount = 0) ∧
  (a.hier.consistent = true → Sat ∧ AnswerExact NC Bot Sub a)

end Sabrina.OWL2.Classification
