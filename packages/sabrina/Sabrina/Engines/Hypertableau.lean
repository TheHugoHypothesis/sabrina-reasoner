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

/-- Lazily prepare a `HypFallback` handle for `CoreTBox p`.
    Returns `none` above `maxConcepts` to avoid clausifying giant TBoxes. -/
def HypFallback.init? (c : CoreTBox p) (ix : CoreTBox.Index)
    (maxConcepts : Nat := 20000) : Option HypFallback :=
  if c.table.nodes.size ≤ maxConcepts then
    some { cb := Thunk.mk fun _ => compileClauseBase c ix }
  else none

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
    (`checkIntRefuteRoot`). -/
def HypFallback.trySatOrRefuteDetailed (hf : HypFallback) (c : CoreTBox p) (ix : CoreTBox.Index)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx) (stOrig : State)
    (premises : Array Nat) (params? : Option HypParams := none)
    (satCands? : Option (Nat → Array Nat) := none) :
    HypOutcome :=
  -- Use `stOrig` for saturation transfer / clash checks so any emitted `IntRefute` is valid
  -- against `stOrig`, while `extractLocalGraph` aligns `nomOverrides` with `(stSat, critSat, ctxSat)`.
  let p0 := premises.getD 0 0
  let cb := hf.cb.get
  let params : HypParams := match params? with
    | some ps => ps
    | none =>
      if cb.hasDisjNodes || cb.hasDisjClauses then
        { maxNodes := 256, maxVisits := 6000 }
      else
        { maxNodes := 512, maxVisits := 6000 }
  match runHyp cb stOrig premises params (some (stSat, critSat, ctxSat)) satCands? with
  | .openGraph g =>
    if checkLocalModel c ix stSat critSat ctxSat g then
      Observability.emit "coupled.hyp" (fun _ => [("res", .str "sat"), ("p0", .nat p0), ("nodes", .nat g.rep.size)]) fun _ => .sat g
    else if stSat.rep.size > stOrig.rep.size then
      -- On a grafted ABox/stacked base, retry model search transferring directly from `stSat`
      -- so nominal nodes inherit grafted ABox labels (open models only; never return `IntRefute`).
      match runHyp cb stSat premises params (some (stSat, critSat, ctxSat)) satCands? with
      | .openGraph g2 =>
        if checkLocalModel c ix stSat critSat ctxSat g2 then
          Observability.emit "coupled.hyp" (fun _ => [("res", .str "sat"), ("p0", .nat p0), ("nodes", .nat g2.rep.size)]) fun _ => .sat g2
        else
          Observability.emit "coupled.hyp" (fun _ => [("res", .str "sat_rej"), ("p0", .nat p0), ("nodes", .nat g2.rep.size)]) fun _ => .satRej
      | _ =>
        Observability.emit "coupled.hyp" (fun _ => [("res", .str "sat_rej"), ("p0", .nat p0), ("nodes", .nat g.rep.size)]) fun _ => .satRej
    else
      Observability.emit "coupled.hyp" (fun _ => [("res", .str "sat_rej"), ("p0", .nat p0), ("nodes", .nat g.rep.size)]) fun _ => .satRej
  | .closed pf _ _ =>
    if checkIntRefuteRoot c ix stOrig premises pf then
      Observability.emit "coupled.hyp" (fun _ => [("res", .str "unsat"), ("p0", .nat p0)]) fun _ => .unsat pf
    else
      Observability.emit "coupled.hyp" (fun _ => [("res", .str "unsat_rej"), ("p0", .nat p0)]) fun _ => .unknown
  | .unknown reason nodes visits =>
    Observability.emit "coupled.hyp" (fun _ => [("res", .str "unkn"), ("p0", .nat p0), ("why", .str reason), ("nodes", .nat nodes), ("visits", .nat visits)]) fun _ => .unknown

/-- Convenience wrapper returning `Option (Sum LocalGraph IntRefute)`. -/
def HypFallback.trySatOrRefute (hf : HypFallback) (c : CoreTBox p) (ix : CoreTBox.Index)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx) (stOrig : State)
    (premises : Array Nat) (params? : Option HypParams := none)
    (satCands? : Option (Nat → Array Nat) := none) :
    Option (Sum LocalGraph IntRefute) :=
  match hf.trySatOrRefuteDetailed c ix stSat critSat ctxSat stOrig premises params? satCands? with
  | .sat g => some (.inl g)
  | .unsat pf => some (.inr pf)
  | .satRej | .unknown => none

end Sabrina.OWL2.Hypertableau
