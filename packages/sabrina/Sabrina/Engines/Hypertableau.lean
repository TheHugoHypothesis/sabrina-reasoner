import Sabrina.Engines.Hypertableau.Search

/-! # E-HYP: Modular Hypertableau Engine Facade

    Exposes a narrow, lazy, kernel-checked fallback interface (`HypFallback`) for callers in
    `Procedures/` and `Strategy/`:
    - `HypFallback.init` wraps `compileClauseBase` in a `Thunk` so ontologies solved without
      hypertableau pay **zero** compilation or memory overhead.
    - `HypFallback.trySatOrRefute` runs `E-HYP` and validates every proposed `LocalGraph` via
      `checkLocalModel` and every proposed `IntRefute` via `checkIntRefuteRoot` at the engine
      boundary before returning.
-/

namespace Sabrina.OWL2.Hypertableau

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Coupled

/-- Lazy handle to a compiled `ClauseBase` for per-class fallback queries. -/
structure HypFallback where
  cb : Thunk ClauseBase

/-- Lazily prepare a `HypFallback` handle for `CoreTBox p`: the first question that is worth it makes the clauses. -/
def HypFallback.init (c : CoreTBox p) (ix : CoreTBox.Index) : HypFallback :=
  { cb := Thunk.mk fun _ => compileClauseBase c ix }

/-- The work the hypertableau gets in a turn worth `work`. It decides what the model search cannot (`clashed`: a clash
on every branch), so then it gets all of it, on an ontology of any size (`obo2022_envo`). Where the model search only
ran out of work, the hypertableau seldom does better, so there it pays for its translation into clauses, about a step
for each concept, and a turn that is not worth that leaves it out (`ore_ont_5260`, `ore_ont_15687`). -/
def turnWork (c : CoreTBox p) (clashed : Bool) (work : Nat) : Nat :=
  if clashed then work else work - c.table.nodes.size

/-- Detailed outcome of `HypFallback.trySatOrRefuteDetailed`, distinguishing a verified model,
    a verified refutation, an open `stOrig` model rejected only against grafted `stSat`, and
    budget exhaustion. -/
inductive HypOutcome where
  | sat (g : LocalGraph)
  | unsat (pf : IntRefute)
  | satRej
  | unknown

/-- Try deciding `premises` via `E-HYP`, verifying any open model against
    `(stSat, critSat, ctxSat)` (`checkLocalModel`) and any refutation against `stOrig`
    (`checkIntRefuteRoot`). The search stops after `work` (`HypParams.maxWork`). -/
def HypFallback.trySatOrRefuteDetailed (hf : HypFallback) (c : CoreTBox p) (ix : CoreTBox.Index)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx) (stOrig : State)
    (premises : Array Nat) (work : Nat)
    (satCands? : Option (Nat → Array Nat) := none) :
    HypOutcome :=
  -- Use `stOrig` for saturation transfer / clash checks so any emitted `IntRefute` is valid
  -- against `stOrig`, while `extractLocalGraph` aligns `nomOverrides` with `(stSat, critSat, ctxSat)`.
  let p0 := premises.getD 0 0
  let cb := hf.cb.get
  let params : HypParams := { maxWork := work }
  let accept := checkLocalModel c ix stSat critSat ctxSat
  match runHyp cb stOrig premises params (some (stSat, critSat, ctxSat)) satCands? accept with
  | .openGraph g | .rejectedGraph g _ =>
    if accept g then
      Observability.emit "coupled.hyp" (fun _ => [("res", .str "sat"), ("p0", .nat p0), ("nodes", .nat g.rep.size)]) fun _ => .sat g
    else if stSat.rep.size > stOrig.rep.size then
      -- On a grafted ABox/stacked base, retry model search transferring directly from `stSat`
      -- so nominal nodes inherit grafted ABox labels (open models only; never return `IntRefute`).
      match runHyp cb stSat premises params (some (stSat, critSat, ctxSat)) satCands? accept with
      | .openGraph g2 =>
        if accept g2 then
          Observability.emit "coupled.hyp" (fun _ => [("res", .str "sat"), ("p0", .nat p0), ("nodes", .nat g2.rep.size)]) fun _ => .sat g2
        else
          Observability.emit "coupled.hyp" (fun _ => [("res", .str "sat_rej"), ("p0", .nat p0), ("nodes", .nat g2.rep.size)]) fun _ => .satRej
      | _ =>
        Observability.emit "coupled.hyp" (fun _ => [("res", .str "sat_rej"), ("p0", .nat p0), ("nodes", .nat g.rep.size)]) fun _ => .satRej
    else
      Observability.emit "coupled.hyp" (fun _ => [("res", .str "sat_rej"), ("p0", .nat p0), ("nodes", .nat g.rep.size)]) fun _ => .satRej
  | .closed hpf _ =>
    let pf := hpf.toIntRefute (.ofList [(0, 0)]) 1
    if checkIntRefuteRoot c ix stOrig premises pf then
      Observability.emit "coupled.hyp" (fun _ => [("res", .str "unsat"), ("p0", .nat p0)]) fun _ => .unsat pf
    else
      Observability.emit "coupled.hyp" (fun _ => [("res", .str "unsat_rej"), ("p0", .nat p0)]) fun _ => .unknown
  | .unknown reason nodes visits =>
    Observability.emit "coupled.hyp" (fun _ => [("res", .str "unkn"), ("p0", .nat p0), ("why", .str reason), ("nodes", .nat nodes), ("visits", .nat visits)]) fun _ => .unknown

end Sabrina.OWL2.Hypertableau
