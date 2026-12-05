import Lean.Data.Json

/-!
# Structured tracing (layer 0)

One place for every diagnostic SABRINA prints. Imports nothing from SABRINA, so any layer may use
it (ARCHITECTURE.md, "Observability").

* `timed name k fields` runs `k ()` and, when tracing is on, prints one JSON line with the
  elapsed milliseconds and `fields` computed from the result.
* `emit name fields k` prints one JSON line (a point event: a decision or a counter) and continues.
* `profileLine line k` prints a legacy `--profile-pairs` text line. The text format is kept
  byte-for-byte because benchmark scripts parse it.

All three are *logically* `k ()` (`timed_eq`, `emit_eq`, `profileLine_eq` hold by `rfl`), so
wrapping proved code in them changes no theorem. The printing happens only in the
`implemented_by` runtime versions.

Tracing is off by default. `sabrina-query --trace` and `sabrina-dev` switch it on with
`setEnabled`. Lines go to stderr and look like
`{"trace":"coupled.saturate","ms":37775,"nodes":58551}`.
-/

namespace Sabrina.Observability

open Lean

/-- A field value of a trace event. -/
inductive Val where
  | str (s : String)
  | nat (n : Nat)
  | bool (b : Bool)
  | json (j : Json)

def Val.toJson : Val → Json
  | .str s => Json.str s
  | .nat n => Lean.toJson n
  | .bool b => Lean.toJson b
  | .json j => j

/-- Render one event as a single JSON line. -/
def renderEvent (name : String) (fields : List (String × Val)) : String :=
  (Json.mkObj (("trace", Json.str name) :: fields.map fun (k, v) => (k, v.toJson))).compress

initialize traceRef : IO.Ref Bool ← IO.mkRef false

/-- Turn structured tracing on or off for this process. -/
def setEnabled (b : Bool) : IO Unit := traceRef.set b

/-- Whether structured tracing is on. -/
def isEnabled : BaseIO Bool := traceRef.get

private unsafe def timedImpl {α : Type} (name : String) (k : Unit → α)
    (fields : α → List (String × Val) := fun _ => []) : α :=
  if !(unsafeBaseIO traceRef.get) then k ()
  else unsafeBaseIO do
    let t0 ← IO.monoNanosNow
    let r ← match ← (IO.lazyPure k).toBaseIO with
      | .ok r => pure r
      | .error _ => pure (k ())
    let t1 ← IO.monoNanosNow
    let ms := (t1 - t0) / 1000000
    let _ ← (IO.eprintln (renderEvent name (("ms", .nat ms) :: fields r))).toBaseIO
    return r

/-- Run `k ()`; when tracing is on, report its wall time and `fields` of the result. -/
@[never_extract, implemented_by timedImpl]
def timed {α : Type} (name : String) (k : Unit → α)
    (fields : α → List (String × Val) := fun _ => []) : α :=
  k ()

private unsafe def emitImpl {α : Type} (name : String) (fields : Unit → List (String × Val))
    (k : Unit → α) : α :=
  if unsafeBaseIO traceRef.get then
    unsafeBaseIO do
      let _ ← (IO.eprintln (renderEvent name (fields ()))).toBaseIO
      return k ()
  else k ()

/-- Report a point event (a decision or counters) when tracing is on, then continue. -/
@[never_extract, implemented_by emitImpl]
def emit {α : Type} (name : String) (fields : Unit → List (String × Val)) (k : Unit → α) : α :=
  k ()

/-- Print a legacy `--profile-pairs` text line (format consumed by benchmark scripts). The caller
    decides whether profiling is on; this is the only place that calls `dbgTrace`. -/
@[inline] def profileLine {α : Type} (line : String) (k : Unit → α) : α :=
  dbgTrace line k

@[simp] theorem timed_eq {α : Type} (name : String) (k : Unit → α) (f : α → List (String × Val)) :
    timed name k f = k () := rfl

@[simp] theorem emit_eq {α : Type} (name : String) (f : Unit → List (String × Val)) (k : Unit → α) :
    emit name f k = k () := rfl

@[simp] theorem profileLine_eq {α : Type} (line : String) (k : Unit → α) :
    profileLine line k = k () := rfl

/-- IO-level stage: report the wall time of `act` when tracing is on. -/
def stageIO {α : Type} (name : String) (act : IO α)
    (fields : α → List (String × Val) := fun _ => []) : IO α := do
  if !(← isEnabled) then return ← act
  let t0 ← IO.monoNanosNow
  let r ← act
  let t1 ← IO.monoNanosNow
  IO.eprintln (renderEvent name (("ms", .nat ((t1 - t0) / 1000000)) :: fields r))
  return r

end Sabrina.Observability
