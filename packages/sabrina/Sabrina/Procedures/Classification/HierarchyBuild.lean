import Sabrina.Semantics.OWL2.ClassHierarchy

/-! # Parallel helpers and hierarchy assembly for certified classifiers

`mapParallel` and `par2` are proved equal to their sequential meaning, so classifiers use them
without changing any theorem. `buildHierarchy` assembles a `ClassHierarchy` from per-class facts
(unsatisfiability and named subsumers); equivalences and direct parents are derived from them. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Classification

private def spawnChunks {α β : Type} (chunk : Nat) (f : α → β) :
    Nat → List α → List (Task (List β))
  | 0, xs => [Task.pure (xs.map f)]
  | _ + 1, [] => []
  | workers + 1, x :: xs =>
    let (front, rest) := (x :: xs).splitAt chunk
    Task.spawn (fun () => front.map f) :: spawnChunks chunk f workers rest

private theorem spawnChunks_get {α β : Type} (chunk : Nat) (f : α → β)
    (workers : Nat) (xs : List α) :
    (spawnChunks chunk f workers xs).flatMap Task.get = xs.map f := by
  induction workers generalizing xs with
  | zero => simp [spawnChunks]
  | succ workers ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [spawnChunks, List.splitAt_eq, List.flatMap_cons, Task.spawn, ih]
      rw [← List.map_append, List.take_append_drop]

/-- Dynamic work-stealing parallel map: splits `xs` into fine-grained batches (~64× `workers` tasks)
    so Lean's work-stealing thread pool balances uneven critical classes dynamically while avoiding
    per-item task overhead on trivial classes. Kernel-proved equal to `xs.map f`. -/
def mapParallel {α β : Type} (workers : Nat) (f : α → β) (xs : List α) (tpw : Nat := 64) : List β :=
  if workers ≤ 1 || xs.length ≤ 1 then xs.map f
  else
    let targetTasks := min (workers * tpw) xs.length
    let chunk := max 1 ((xs.length + targetTasks - 1) / targetTasks)
    (spawnChunks chunk f targetTasks xs).flatMap Task.get

theorem mapParallel_eq {α β : Type} (workers : Nat) (f : α → β) (xs : List α) (tpw : Nat) :
    mapParallel workers f xs tpw = xs.map f := by
  unfold mapParallel
  split
  · rfl
  · apply spawnChunks_get

/-- Evaluate `a ()` on its own task while evaluating `b ()`; semantically `(a (), b ())`.
    `@[noinline]` keeps the compiler from floating `b`'s work past `a`'s join. -/
@[noinline] def par2 {α β : Type} (a : Unit → α) (b : Unit → β) : α × β :=
  let t := Task.spawn a
  let y := b ()
  (t.get, y)

theorem par2_eq {α β : Type} (a : Unit → α) (b : Unit → β) :
    par2 a b = (a (), b ()) := rfl

/-- Assemble a consistent `ClassHierarchy` from per-class facts: an unsatisfiable class is below
    every class, a satisfiable one below exactly `subsOf a`. -/
def buildHierarchy (namedClasses : List IRI)
    (isUnsat : IRI → Bool) (subsOf : IRI → Array IRI) (numWorkers : Nat := 8) : ClassHierarchy :=
  let unsat := namedClasses.filter isUnsat
  let subs := namedClasses.flatMap fun a =>
    if isUnsat a then namedClasses.map (a, ·)
    else (subsOf a).toList.map (a, ·)
  let (eqGroups, dpList) := Id.run do
    let unsatSet : Std.HashSet IRI := unsat.foldl (fun s c => s.insert c) {}
    let satClasses := namedClasses.filter fun c => !unsatSet.contains c
    let satArr : Array IRI := satClasses.toArray
    let nSat := satArr.size
    let mut iriToId : Std.HashMap IRI Nat := {}
    for i in [0:nSat] do
      let c := satArr[i]!
      if !iriToId.contains c then
        iriToId := iriToId.insert c i
    let satIdList := List.range nSat
    -- Build dense integer subsumer arrays & hash sets in parallel
    let supsPairs : Array (Array Nat × Std.HashSet Nat) :=
      (mapParallel numWorkers (fun i => Id.run do
        let c := satArr[i]!
        let mut s : Std.HashSet Nat := ({} : Std.HashSet Nat).insert i
        let mut arr : Array Nat := #[i]
        for b in subsOf c do
          if let some j := iriToId[b]? then
            if !s.contains j then
              s := s.insert j
              arr := arr.push j
        return (arr, s)) satIdList).toArray
    -- Equivalence classes over integer IDs
    let mut seenEq : Array Bool := Array.replicate nSat false
    let mut eqs : Array (List IRI) := #[]
    for i in [0:nSat] do
      if !seenEq[i]! then
        let (arrI, _) := supsPairs[i]!
        let mut grpIds : Array Nat := #[]
        let mut hasI := false
        for j in arrI do
          if (supsPairs[j]!.2).contains i then
            grpIds := grpIds.push j
            if j == i then hasI := true
        if !hasI then grpIds := #[i] ++ grpIds
        let mut grpIRIs : Array IRI := Array.mkEmpty grpIds.size
        for j in grpIds do
          seenEq := seenEq.set! j true
          grpIRIs := grpIRIs.push satArr[j]!
        eqs := eqs.push grpIRIs.toList
    -- Direct parents (transitive reduction) in parallel over integer IDs
    let dps : List (IRI × List IRI) :=
      mapParallel numWorkers (fun i => Id.run do
        let (arrI, _) := supsPairs[i]!
        let mut strictSups : Array Nat := #[]
        for p in arrI do
          if p != i && !(supsPairs[p]!.2).contains i then
            strictSups := strictSups.push p
        let mut direct : Array IRI := #[]
        for p in strictSups do
          let mut hasMid := false
          for mid in strictSups do
            if mid != p && (supsPairs[mid]!.2).contains p && !(supsPairs[p]!.2).contains mid then
              hasMid := true; break
          if !hasMid then
            direct := direct.push satArr[p]!
        let parents := if direct.isEmpty then [thing] else direct.toList
        return (satArr[i]!, parents)) satIdList
    return (eqs.toList, dps)
  {
    consistent := true
    classes := namedClasses
    unsatisfiable := unsat
    subsumptions := subs
    equivalences := eqGroups
    directParents := dpList
  }

end Sabrina.OWL2.Classifiers
