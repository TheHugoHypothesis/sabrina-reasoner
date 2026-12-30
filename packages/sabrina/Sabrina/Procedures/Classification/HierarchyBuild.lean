import Sabrina.Semantics.OWL2.ClassHierarchy
import Sabrina.Logics.Parallel
import Sabrina.Observability.MemoryBudget

/-! # Parallel helpers and hierarchy assembly for certified classifiers

`mapParallel` and `par2` are proved equal to their sequential meaning, so classifiers use them
without changing any theorem. `buildHierarchy` assembles a `ClassHierarchy` from per-class facts
(unsatisfiability and named subsumers). -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Classification
open Sabrina.Parallel (spawnChunks)

/-- `xs` in at most `n + 1` parts of `chunk` elements; the last has the rest. -/
def partsOf {α : Type} (chunk : Nat) : Nat → List α → List (List α)
  | 0, xs => [xs]
  | _ + 1, [] => []
  | n + 1, x :: xs =>
    let (front, rest) := (x :: xs).splitAt chunk
    front :: partsOf chunk n rest

/-- The result of every part. Those without one gave their memory back (`Observability.attempt`): they run again, half
as many side by side in every round, and those left after the last round alone, one by one. -/
def finishParts {α β : Type} (f : α → β) : Nat → List (α × Option β) → List β
  | 0, ys => ys.map fun y => match y.2 with
    | some r => r
    | none => f y.1
  | rounds + 1, ys =>
    if ys.all (·.2.isSome) then finishParts f 0 ys
    else
      let sideBySide := 2 ^ (rounds + 1)
      let again := fun (y : α × Option β) => (y.1, match y.2 with
        | some r => some r
        | none => Observability.attempt f y.1)
      finishParts f rounds
        ((spawnChunks ((ys.length + sideBySide - 1) / sideBySide) again sideBySide ys).flatMap Task.get)

/-- Dynamic work-stealing parallel map: splits `xs` into fine-grained batches (~64× `workers` tasks)
    so Lean's work-stealing thread pool balances uneven critical classes dynamically while avoiding
    per-item task overhead on trivial classes. Under memory pressure batches give up and run again beside fewer others
    (`finishParts`). Kernel-proved equal to `xs.map f`. -/
def mapParallel {α β : Type} (workers : Nat) (f : α → β) (xs : List α) (tpw : Nat := 64) : List β :=
  if workers ≤ 1 || xs.length ≤ 1 then xs.map f
  else
    let targetTasks := min (workers * tpw) xs.length
    let chunk := max 1 ((xs.length + targetTasks - 1) / targetTasks)
    let parts := partsOf chunk targetTasks xs
    let run := fun part => (part, Observability.attempt (·.map f) part)
    (finishParts (·.map f) (workers.log2 - 1) ((spawnChunks 1 run parts.length parts).flatMap Task.get)).flatten

/-- Evaluate `a ()` on its own task while evaluating `b ()`; semantically `(a (), b ())`.
    Under memory pressure (`memoryTight`) runs sequentially; if memory fills while both run,
    one yields (`Observability.attempt`) and is re-run alone after the other finishes.
    `@[noinline]` keeps the compiler from floating `b`'s work past `a`'s join. -/
@[noinline] def par2 {α β : Type} (a : Unit → α) (b : Unit → β) : α × β :=
  if Observability.memoryTight 0 then
    let x := a ()
    let y := b ()
    (x, y)
  else
    let t := Task.spawn fun _ => Observability.attempt a ()
    let y? := Observability.attempt b ()
    let x? := t.get
    let x := match x? with | some x => x | none => a ()
    let y := match y? with | some y => y | none => b ()
    (x, y)

/-- Assemble a consistent `ClassHierarchy` from per-class facts: an unsatisfiable class is below
    every class, a satisfiable one below exactly `subsOf a`. -/
def buildHierarchy (namedClasses : List IRI)
    (isUnsat : IRI → Bool) (subsOf : IRI → Array IRI) (_numWorkers : Nat := 8) : ClassHierarchy :=
  { consistent := true
    classes := namedClasses
    unsatisfiable := namedClasses.filter isUnsat
    pairs := namedClasses.flatMap fun a =>
      if isUnsat a then [] else (subsOf a).toList.map (a, ·)
    bots := namedClasses.filter isUnsat }

end Sabrina.OWL2.Classifiers
