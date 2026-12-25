/-!
# Memory at the end of a run (layer 0)

Taking a large saturation graph apart, object by object, takes seconds, and the end of the process frees it anyway.
`leaveAllocated final x r` is logically `r` (`leaveAllocated_eq` holds by `rfl`). At runtime, in a process that runs one
command (`setOneShot`), the first call with `final` drops `x` with `Runtime.forget`: its memory stays taken until the
process ends. Only the first: a command may classify many times (rules, ABox services), and what is left must not add
up. A process that goes on, such as the session server, never calls `setOneShot` and frees as usual.
-/

namespace Sabrina.Observability

initialize mayLeaveRef : IO.Ref Bool ← IO.mkRef false

/-- Say that this process ends after one command, so that one large object may be left to the end of the process. -/
def setOneShot : IO Unit := mayLeaveRef.set true

private unsafe def leaveAllocatedImpl {α β : Type} (final : Bool) (x : α) (r : β) : β :=
  if final then
    unsafeBaseIO do
      if ← mayLeaveRef.modifyGet fun may => (may, false) then Runtime.forget x
      return r
  else r

/-- `r`. In a one-command process, the first time that `final` holds, `x` is not freed. -/
@[never_extract, noinline, implemented_by leaveAllocatedImpl]
def leaveAllocated {α β : Type} (_final : Bool) (_x : α) (r : β) : β := r

@[simp] theorem leaveAllocated_eq {α β : Type} (final : Bool) (x : α) (r : β) : leaveAllocated final x r = r := rfl

end Sabrina.Observability
