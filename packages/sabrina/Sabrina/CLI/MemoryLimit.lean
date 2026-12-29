import Sabrina.CLI.Response
import Sabrina.Observability.MemoryBudget
import Sabrina.Observability.Trace

/-! The memory budget of a program: what it prints when the budget is not enough, and its answers beside the thread
that watches the budget (`Observability.watchMemory`). -/

namespace Sabrina.CLI.MemoryLimit

open Lean
open Sabrina.Observability

/-- Start to watch the budget. When it is used up in spite of everything, the process answers so and ends. -/
def watch (budget? : Option Nat) : IO Unit :=
  watchMemory budget? (onFull := fun budget => do
    let stdout ← IO.getStdout
    stdout.putStrLn (decline "UNKNOWN" [
      ("reason", toJson s!"needs more than {showGB budget} of memory (--memory sets the budget)"),
      ("memory_budget_bytes", toJson budget)]).compress
    stdout.flush
    -- `exit` ends the process only on the main thread.
    IO.Process.forceExit 2) (onLevel := fun level used budget => do
      if ← isEnabled then
        IO.eprintln (renderEvent "memory.level" [
          ("level", .nat level), ("used_mb", .nat (used / 1000000)),
          ("budget_mb", .nat (budget / 1000000))]))

/-- `answer`, and if it is no verdict (`code` 2) and a search gave up for lack of memory, a field that says so. -/
def note (code : UInt32) (answer : Json) : IO Json := do
  match ← takeMemoryShort, answer with
  | some budget, .obj fields =>
    if code != 2 then return answer
    return .obj (fields.insert "memory" (toJson
      s!"a search stopped at the memory budget of {showGB budget}; more may give an answer (--memory)"))
  | _, _ => return answer

/-- Print the answer of the process, unless the watching thread ends it already. -/
def say (code : UInt32) (answer : Json) : IO UInt32 := do
  let answer ← note code answer
  beginAnswer
  IO.println answer.compress
  return code

/-- The value of `--memory`: a size, or `none` for no budget. -/
def parse (text : String) : Except String Nat :=
  if text == "none" then .ok 0 else
  match parseSize? text with
  | some 0 | none => .error s!"expected a size such as 8G or 512M, or 'none', for --memory, got '{text}'"
  | some n => .ok n

end Sabrina.CLI.MemoryLimit
