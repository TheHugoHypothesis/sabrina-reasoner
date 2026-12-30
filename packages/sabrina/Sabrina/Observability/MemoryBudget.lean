import Std.Data.HashMap

/-!
# Memory budget (layer 0)

A run has a budget of memory and gets slower instead of larger as it fills. `watchMemory` starts a thread that compares
the memory of the process with the budget and sets a level; the code that can do with less asks for it:

* from one half on, `memoryTight` holds: caches stay empty, and searches keep fewer copies of their state;
* from three quarters on, work that runs beside other work (`attempt`) gives its memory back, one search at a time
  (`outOfRoom`), and is done again later, beside less work and at last alone (`Procedures/.../HierarchyBuild.lean`);
* from nine tenths on, a search that runs alone gives up as well, so that another engine may answer;
* at the budget the process says so and ends, before the system ends it without an answer.

Logically nothing of this exists: `memoryTight` and `outOfRoom` are `false` and `attempt f x` is `some (f x)`, all by
`rfl`. What they say at runtime steers untrusted searches, whose answers the Kernel checks, or says that `f x` has to
be computed again. Without `watchMemory` the level stays low.
-/

namespace Sabrina.Observability

/-- `0` low, `1` tight, `2` nearly full, `3` full. -/
initialize memoryLevelRef : IO.Ref Nat ← IO.mkRef 0
/-- The budget in bytes, `0` for none. -/
initialize memoryBudgetRef : IO.Ref Nat ← IO.mkRef 0
/-- The level was `2` or more at some time: until then nothing gave up. -/
initialize memoryPressedRef : IO.Ref Bool ← IO.mkRef false
/-- One search is asked to give its memory back. -/
initialize giveBackRef : IO.Ref Bool ← IO.mkRef false
/-- The threads that run an `attempt`, and whether it gave up. -/
initialize attemptsRef : IO.Ref (Std.HashMap UInt64 Bool) ← IO.mkRef {}
/-- A search gave up though it ran alone, so more memory might have given an answer. -/
initialize memoryShortRef : IO.Ref Bool ← IO.mkRef false
/-- The answer is being written, so the watching thread must not write another. -/
initialize answeringRef : IO.Ref Bool ← IO.mkRef false

/-- The memory that the process holds, in bytes. The runtime has this function for every system. -/
@[extern "_ZN4lean15get_current_rssEv"] private opaque residentBytes : BaseIO USize

/-- Whether the search of this thread gives up now: every one that runs alone when the budget is full, and of those
that run side by side the one that sees the request first. One that gave up goes on giving up until its attempt ends. -/
private def givesBack (level : Nat) : BaseIO Bool := do
  let tid ← IO.getTID
  match (← attemptsRef.get)[tid]? with
  | some true => return true
  | some false =>
    if level ≥ 3 then
      attemptsRef.modify (·.insert tid true)
      return true
    let asked ← giveBackRef.modifyGet fun asked => (asked, false)
    if !asked then return false
    -- At level 2 only give back while another attempt is still active beside this one.
    attemptsRef.modifyGet fun m =>
      let other := m.fold (init := false) fun acc t gave => acc || (t != tid && !gave)
      if other then (true, m.insert tid true) else (false, m)
  | none =>
    if level ≥ 3 then
      -- Re-check live RSS so a new stage doesn't abort on a stale level 3 after memory was freed.
      let budget ← memoryBudgetRef.get
      if budget > 0 && (← residentBytes).toNat * 10 < budget * 9 then
        return false
      memoryShortRef.set true
      return true
    return false

-- As with `abandoned`, the result does not depend on `step`, and the compiler would ask only once. The level is
-- shared by all threads, so only some steps look at it.
set_option compiler.extract_closed false in
@[never_extract, noinline] private unsafe def outOfRoomImpl (step : Nat) : Bool :=
  if step % 16 != 0 then false else unsafeBaseIO do
    let level ← memoryLevelRef.get
    if level < 2 then return false
    givesBack level

/-- Whether the search should give its memory back and end undecided. `step` tells one question from the next. -/
@[never_extract, noinline, implemented_by outOfRoomImpl]
def outOfRoom (_step : Nat) : Bool := false

@[simp] theorem outOfRoom_eq (step : Nat) : outOfRoom step = false := rfl

set_option compiler.extract_closed false in
@[never_extract, noinline] private unsafe def memoryTightImpl (_step : Nat) : Bool :=
  unsafeBaseIO do return (← memoryLevelRef.get) ≥ 1

/-- Whether half of the memory budget is in use. `step` tells one question from the next. -/
@[never_extract, noinline, implemented_by memoryTightImpl]
def memoryTight (_step : Nat) : Bool := false

@[simp] theorem memoryTight_eq (step : Nat) : memoryTight step = false := rfl

set_option compiler.extract_closed false in
@[never_extract, noinline] private unsafe def gaveBackImpl (_step : Nat) : Bool :=
  unsafeBaseIO do
    let tid ← IO.getTID
    return (← attemptsRef.get)[tid]? == some true

/-- Whether the current thread's `attempt` has already given its memory back. Logically `false`. -/
@[never_extract, noinline, implemented_by gaveBackImpl]
def gaveBack (_step : Nat) : Bool := false

@[simp] theorem gaveBack_eq (step : Nat) : gaveBack step = false := rfl

private unsafe def attemptImpl {α β : Type} (f : α → β) (x : α) : Option β := unsafeBaseIO do
  if (← memoryBudgetRef.get) == 0 then return some (f x)
  let tid ← IO.getTID
  -- Reentrant on the same thread: keep the outer attempt entry intact.
  match (← attemptsRef.get)[tid]? with
  | some true => return none
  | some false =>
    let r ← (IO.lazyPure fun _ => f x).toBaseIO
    let gaveUp := (← attemptsRef.get)[tid]? == some true
    match r with
    | .ok r => return if gaveUp then none else some r
    | .error _ => return none
  | none =>
    -- Nothing more starts beside other work while the memory is nearly full.
    let starts ← do
      if (← memoryPressedRef.get) && (← memoryLevelRef.get) ≥ 2 then
        attemptsRef.modifyGet fun m => if m.isEmpty then (true, m.insert tid false) else (false, m)
      else
        attemptsRef.modify (·.insert tid false)
        pure true
    if !starts then return none
    let r ← (IO.lazyPure fun _ => f x).toBaseIO
    let gaveUp ← attemptsRef.modifyGet fun m => (m[tid]? == some true, m.erase tid)
    match r with
    | .ok r => return if gaveUp then none else some r
    | .error _ => return none

/-- `some (f x)`. At runtime `none` when `f x` gave its memory back or did not start for lack of it; then `f x` is to
be computed once more. Meant for work that runs beside other work. -/
@[never_extract, noinline, implemented_by attemptImpl]
def attempt {α β : Type} (f : α → β) (x : α) : Option β := some (f x)

@[simp] theorem attempt_eq {α β : Type} (f : α → β) (x : α) : attempt f x = some (f x) := rfl

/-! ## The watching thread -/

@[extern "lean_uv_get_total_memory"] private opaque totalMemory : IO UInt64
@[extern "lean_uv_get_free_memory"] private opaque freeMemory : IO UInt64

/-- The number after `key` in a file of lines `key number …`, such as `/proc/meminfo`. -/
private def numberAfter? (text key : String) : Option Nat :=
  (text.splitOn "\n").findSome? fun line =>
    match (line.splitOn " ").filter (· != "") with
    | k :: n :: _ => if k == key then n.toNat? else none
    | _ => none

private def readNat? (path : String) : IO (Option Nat) := do
  try return (← IO.FS.readFile path).trimAscii.toString.toNat? catch _ => return none

/-- What a control group (a container, a `systemd` unit) at `dir` still lets the process take: its limit less what it
uses, apart from the files that the system would drop. `none` without a limit. -/
private def groupRoom? (dir : String) : IO (Option Nat) := do
  let some limit ← readNat? s!"{dir}/memory.max" | return none
  let used := (← readNat? s!"{dir}/memory.current").getD 0
  let stat ← try IO.FS.readFile s!"{dir}/memory.stat" catch _ => pure ""
  let files := (numberAfter? stat "inactive_file").getD 0 + (numberAfter? stat "active_file").getD 0
  return some (limit - (used - files))

/-- The least room of the control group and the ones around it. -/
private def groupsRoom? : IO (Option Nat) := do
  let text ← try IO.FS.readFile "/proc/self/cgroup" catch _ => return none
  let some path := (text.splitOn "\n").findSome? fun line =>
      if line.startsWith "0::" then some (line.drop 3).toString else none
    | return none
  let mut parts := (path.splitOn "/").filter (· != "")
  let mut room? : Option Nat := none
  for _ in [0:parts.length + 1] do
    if let some r ← groupRoom? ("/".intercalate ("/sys/fs/cgroup" :: parts)) then
      room? := some (min r (room?.getD r))
    parts := parts.dropLast
  return room?

/-- The memory that this process could take now without hurting others, in bytes, or `0` if that is unknown. -/
def freeRoom : IO Nat := do
  if System.Platform.isWindows then return (← freeMemory).toNat
  -- macOS keeps little memory free and gives up caches when asked.
  if System.Platform.isOSX then return (← totalMemory).toNat
  let info ← try IO.FS.readFile "/proc/meminfo" catch _ => pure ""
  let some kB := numberAfter? info "MemAvailable:" | return 0
  let machine := kB * 1024
  return match ← groupsRoom? with
    | some group => min machine group
    | none => machine

private partial def watchLoop (budget : Nat) (onFull : Nat → IO Unit)
    (onLevel : Nat → Nat → Nat → IO Unit) (last : Nat) : IO Unit := do
  let used := (← residentBytes).toNat
  let level := if used * 10 ≥ budget * 9 then 3 else if used * 4 ≥ budget * 3 then 2 else if used * 2 ≥ budget then 1 else 0
  if level != last then
    memoryLevelRef.set level
    if level ≥ 2 then memoryPressedRef.set true
    onLevel level used budget
  if level ≥ 2 then giveBackRef.set true
  -- Nested: `(← …)` in a condition runs whatever stands before it.
  if used ≥ budget then
    if !(← answeringRef.modifyGet fun a => (a, true)) then
      onFull budget
  IO.sleep (if level == 0 then 20 else 5)
  watchLoop budget onFull onLevel level

/-- Keep the memory of the process below `budget?` bytes, or nearly all that is free now if it is `none`; `some 0` is no
budget. If that fails, `onFull budget` says so and ends the process. The thread never ends, so the process has to end
with `IO.Process.exit`. -/
def watchMemory (budget? : Option Nat) (onFull : Nat → IO Unit)
    (onLevel : Nat → Nat → Nat → IO Unit := fun _ _ _ => pure ()) : IO Unit := do
  let budget ← match budget? with
    | some b => pure b
    | none => return ← watchIf ((← freeRoom) * 95 / 100)
  watchIf budget
where
  watchIf (budget : Nat) : IO Unit := do
    if budget == 0 then return
    memoryBudgetRef.set budget
    let _ ← IO.asTask (watchLoop budget onFull onLevel 0) .dedicated

/-- The process begins to write its answer. It waits forever if the watching thread is ending the process already. -/
def beginAnswer : IO Unit := do
  if ← answeringRef.modifyGet fun a => (a, true) then
    repeat IO.sleep 1000

/-- The answer is written, and the process goes on. -/
def endAnswer : IO Unit := answeringRef.set false

/-- The budget if a search had to give up for it, and forget that. -/
def takeMemoryShort : IO (Option Nat) := do
  if ← memoryShortRef.modifyGet fun short => (short, false) then return some (← memoryBudgetRef.get)
  return none

/-- A size such as `8G`, `512M` or `8GiB` in bytes, with `K`, `M`, `G`, `T` for powers of 1024. -/
def parseSize? (text : String) : Option Nat :=
  let digits := (text.takeWhile Char.isDigit).toString
  let unit := (text.drop digits.length).toString.toUpper
  let factor? : Option Nat := match unit with
    | "" | "B" => some 1
    | "K" | "KB" | "KIB" => some 1024
    | "M" | "MB" | "MIB" => some (1024 ^ 2)
    | "G" | "GB" | "GIB" => some (1024 ^ 3)
    | "T" | "TB" | "TIB" => some (1024 ^ 4)
    | _ => none
  match digits.toNat?, factor? with
  | some n, some factor => some (n * factor)
  | _, _ => none

/-- `bytes` as a readable size (`8.0 GB`, `512 MB`, …), with `K`, `M`, `G` for powers of 1024. -/
def showGB (bytes : Nat) : String :=
  if bytes ≥ 1024 ^ 3 then
    let tenths := (bytes * 10 + 1024 ^ 3 / 2) / 1024 ^ 3
    s!"{tenths / 10}.{tenths % 10} GB"
  else
    let mb := (bytes + 1024 ^ 2 / 2) / 1024 ^ 2
    s!"{max 1 mb} MB"

end Sabrina.Observability
