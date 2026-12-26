/-!
# Work that may turn out not to be needed (layer 0)

`withTask f rest` runs `f` beside `rest`, which may drop the task without reading it. Lean marks a task as cancelled once
nothing refers to it any more, but a running one goes on, and the process waits for it at its end. So long work asks
`abandoned` now and then and stops. It must not start tasks itself: at the end of the process no task is started any
more, and one that waits for another then waits forever. Logically `abandoned` is `false`: where it says `true`, no one
is left to see the result.
-/

namespace Sabrina.Observability

/-- `rest` with the running task of `f`. The compiler starts a task where its result is first used, so a `let` before
work that may not need the result starts nothing. An argument of an unknown function is evaluated first. -/
@[noinline] def withTask {α β : Type} (f : Unit → α) (rest : Task α → β) : β := rest (Task.spawn f)

-- It does not depend on `step`, so the compiler would ask once, when the program starts.
set_option compiler.extract_closed false in
@[never_extract, noinline] private unsafe def abandonedImpl (_step : Nat) : Bool := unsafeBaseIO IO.checkCanceled

/-- Whether this runs in a task that no one refers to any more. `step` tells one question from the next. -/
@[never_extract, noinline, implemented_by abandonedImpl]
def abandoned (_step : Nat) : Bool := false

@[simp] theorem abandoned_eq (step : Nat) : abandoned step = false := rfl

end Sabrina.Observability
