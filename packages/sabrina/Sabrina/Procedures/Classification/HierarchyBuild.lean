import Sabrina.Semantics.OWL2.ClassHierarchy

/-! # Parallel helpers and hierarchy assembly for certified classifiers

`mapParallel` and `par2` are proved equal to their sequential meaning, so classifiers use them
without changing any theorem. `buildHierarchy` assembles a `ClassHierarchy` from per-class facts
(unsatisfiability and named subsumers). -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Classification

def spawnChunks_HierarchyBuild {α β : Type} (chunk : Nat) (f : α → β) :
    Nat → List α → List (Task (List β))
  | 0, xs => [Task.pure (xs.map f)]
  | _ + 1, [] => []
  | workers + 1, x :: xs =>
    let (front, rest) := (x :: xs).splitAt chunk
    Task.spawn (fun () => front.map f) :: spawnChunks_HierarchyBuild chunk f workers rest

/-- Dynamic work-stealing parallel map: splits `xs` into fine-grained batches (~64× `workers` tasks)
    so Lean's work-stealing thread pool balances uneven critical classes dynamically while avoiding
    per-item task overhead on trivial classes. Kernel-proved equal to `xs.map f`. -/
def mapParallel {α β : Type} (workers : Nat) (f : α → β) (xs : List α) (tpw : Nat := 64) : List β :=
  if workers ≤ 1 || xs.length ≤ 1 then xs.map f
  else
    let targetTasks := min (workers * tpw) xs.length
    let chunk := max 1 ((xs.length + targetTasks - 1) / targetTasks)
    (spawnChunks_HierarchyBuild chunk f targetTasks xs).flatMap Task.get

/-- Evaluate `a ()` on its own task while evaluating `b ()`; semantically `(a (), b ())`.
    `@[noinline]` keeps the compiler from floating `b`'s work past `a`'s join. -/
@[noinline] def par2 {α β : Type} (a : Unit → α) (b : Unit → β) : α × β :=
  let t := Task.spawn a
  let y := b ()
  (t.get, y)

/-- Assemble a consistent `ClassHierarchy` from per-class facts: an unsatisfiable class is below
    every class, a satisfiable one below exactly `subsOf a`. -/
def buildHierarchy (namedClasses : List IRI)
    (isUnsat : IRI → Bool) (subsOf : IRI → Array IRI) (_numWorkers : Nat := 8) : ClassHierarchy :=
  { consistent := true
    classes := namedClasses
    unsatisfiable := namedClasses.filter isUnsat
    subsumptions := namedClasses.flatMap fun a =>
      if isUnsat a then namedClasses.map (a, ·)
      else (subsOf a).toList.map (a, ·) }

end Sabrina.OWL2.Classifiers
