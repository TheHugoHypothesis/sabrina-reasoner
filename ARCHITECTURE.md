# SABRINA architecture

SABRINA is an OWL 2 DL reasoner written in Lean 4. It never returns an unchecked answer. Every answer either comes from code with a correctness proof, or is a certificate that a proved checker accepted. All proofs build without `sorry` and use only `propext`, `Classical.choice` and `Quot.sound` (checked by `scripts/verify_axioms.py`).

The design rule: **search where you like, but trust only checkers.** Engines may use any heuristic, budget or parallel schedule. Correctness theorems only ever depend on a checker returning `true`. So engines and strategies can change freely without re-proving anything, as long as they keep producing certificates.

## Layers

Sources live under `packages/sabrina/Sabrina/`. A module may import modules of its own layer or of lower layers only.

| Layer | Folder | Trusted? | Contents |
|---|---|---|---|
| 0 | `Observability/` | no (pure) | Structured tracing and stage timings. Imports nothing from SABRINA, so any layer may use it. |
| 1 | `Logics/` | yes | Proved description-logic theory library (`ALC`, `ALCH`, `ALCHI`, `Graded`, `RoleChains`). |
| 1 | `Semantics/` | yes | The specification: OWL 2 syntax and direct semantics (`OWL2/`), datatypes and data ranges (`Data/`), SWRL syntax and semantics (`Rules/`), normalized-concept semantics (`SROIQD/`). |
| 1 | `Frontend/` | yes | Parsing and serialization (`IO/`: functional syntax, RDF/XML, Turtle), plus preprocessing proved to preserve meaning (`Preprocess/`: normalization, absorption, interning, locality modules). |
| 2 | `Kernel/` | **yes: the checkers** | Certificate checkers with soundness and completeness theorems: `certifySatClosed` and the unravelling lemma (`SaturationCompleteness`), saturation soundness (`SaturationSoundness`), V5 local models (`LocalModelCheck`), V5 refutations (`RefutationCheck`), incremental and data certificates. |
| 3 | `Engines/` | mixed, see below | Algorithms that produce answers or certificates: global saturation (`Saturation/`: `Graph`, `RoleAuto`, `EL`, `ParallelEL`, `Horn`), V5 search (`V5/`), the SROIQ(D) tableau (`Tableau/`), legacy v1 layers (`Legacy/`). |
| 4 | `Procedures/` | yes (thin) | Certified procedures: run engines, check the result with the Kernel, state the correctness theorem (`Classification/`: `SaturationClassifier`, `CoupledClassifier`, `Hierarchy`). |
| 5 | `Strategy/` | no | Chooses procedures, engines and their parameters (`Pipeline/`: profile routing, fallbacks). Never affects correctness. |
| 6 | `Services/` | yes (thin reductions) | User-level tasks expressed as reductions to procedures: materialization (`ABox/`: `CoupledMaterialize`, `Materialize`, `IncrementalABox`), SWRL reductions (`Rules/`), explanations (`Explain/`). |
| 7 | `CLI/` | no | Command line, sessions, JSON responses. |

### Engines: certified vs proved

- **Certified engines** have no correctness proof. Every answer they give is checked by the Kernel. Example: `Engines/Coupled/Search.lean`, the critical-class model search and refutation builder. The Kernel must never import them.
- **Proved engines** carry their own correctness proof, which predates this architecture:
  - **Global saturation** (`Engines/Saturation/Graph.lean`): its soundness is proved in `Kernel/SaturationSoundness.lean`.
  - **SROIQ(D) tableau** (`Engines/Tableau/`): proved as a decision procedure.

  Changing a proved engine means re-proving it. Moving them to "certified" (emitting derivations checked by the Kernel) is future work, recorded in ROADMAP item W.5.

## Import rules

Enforced by `scripts/check_layers.py` (run it next to `verify_axioms.py`):

1. **Hard rules.** These are never allow-listed.
   - The Kernel never imports certified (untrusted) engines (`Engines/Coupled`), Procedures, Strategy, Services or CLI.
   - Observability imports nothing from SABRINA.
2. **Layering.** A module imports only its own layer or lower layers.
3. **Allow-list.** Upward imports that existed when the layers were introduced are listed in `scripts/layer_allowlist.txt`. The list may only shrink: a new upward import fails the check, and an entry that no longer occurs is reported as stale. The 9 current entries:

| Upward import | Why |
|---|---|
| `Kernel/SaturationSoundness` → `Engines/Saturation/Graph` | proved engine: the Kernel proves the saturation sound directly |
| `Kernel/IncrementalCheck` → `Engines/Saturation/Horn/Canonical` | checker reuses the Horn canonical-model structures |
| `Engines/Saturation/{ParallelEL, Horn/Canonical, Horn/NegRefute}` → `Procedures/Classification/Hierarchy` | engines build the hierarchy result type directly; split the type out of `Hierarchy` |
| `Frontend/Preprocess/Normalize` → `Engines/Tableau/SROIQD/{Search, CoreCompleteness}` | normalization reuses tableau lemmas; move them into `Semantics/SROIQD` |
| `Semantics/Data/Datatypes/XMLCorrespondence` → `Engines/Tableau/SROIQD/Termination/XMLLiteralValidation` | validation code lives in the tableau tree; move it to `Semantics/Data` |
| `Semantics/OWL2/StrictOWL2DL` → `Engines/Tableau/SROIQD/Termination/RegularOWL2DLDecision` | strict-mode regularity check uses the tableau's decision; move it to `Semantics` |

### Theorem-level check

`scripts/check_trust.py` checks proofs, where `check_layers.py` checks imports. It starts from every headline theorem of the axiom audit plus every theorem declared in a Kernel module. It follows statements (types) of all constants reached and proofs (values) of all theorems reached, treating definitions as opaque, and fails if it reaches any theorem declared in a certified-engine module (`Engines/Coupled`), including the equation lemmas Lean generates when a proof unfolds an engine definition. A passing run means no correctness proof reasons about what an untrusted engine computes: engines appear in statements only as producers of certificates. A second pass checks that the full closure of every Kernel theorem, definitions included, contains nothing from `Engines/Coupled`, Procedures, Strategy, Services or CLI.

Its first run found one real leak: the V5 procedures relied on `graftStateWithNodeOf_labelList_lt`, a lemma in the untrusted `Engines/Coupled/Search.lean`. Grafting decides the state the Kernel then certifies, so `graftStateWithNodeOf` and its lemmas moved to `Kernel/SaturationGraft.lean`.

Limitation: unfolding by `rfl`/`decide` leaves no constant behind, so such a proof would escape the check. None of the current proofs do this to engine code.

## The certificate / checker interface

Every certified path has the same three parts:

```lean
-- 1. A certificate: plain data, produced by an untrusted engine.
structure Cert where ...                               -- e.g. LocalGraph, IntRefute, (State × crit)

-- 2. A checker in the Kernel: total, executable, Bool-valued.
def check (input : Problem) (c : Cert) : Bool := ...   -- e.g. checkLocalModel, checkIntRefute, certifySatClosed

-- 3. Its theorem, stated only against the Semantics layer.
theorem check_sound    (h : check input c = true) : Spec input c
theorem check_complete (...) : ∃ c, check input c = true   -- when completeness matters
```

A procedure then has the shape:

```lean
def procedure (input) (s : Strategy) : Option Answer :=
  match engine s input with                 -- untrusted, any heuristic
  | some c => if check input c then some (answerOf c) else fallback s input
  | none   => fallback s input

theorem procedure_correct : procedure input s = some a → Correct input a
  -- proved from check_sound alone; the engine is never unfolded except to name its output
```

Existing instances:

| Certificate | Engine | Checker | Theorem |
|---|---|---|---|
| closed saturation graph `(st, crit)` | `runWithABox` | `certifySatClosed` | `certifySatClosed_sound`, `unravel_models` |
| V5 local model `LocalGraph` | `searchSatCoupled`, `buildSharedLocalModel`, `buildCritABoxModel` | `checkLocalModel`, `certLocalCertCtx` | `checkLocalModel_sound_at`, `checkLocalModel_sat_and_nonEntails_at` |
| V5 refutation `IntRefute` | `proveUnsatCoupled` | `checkIntRefute` | `checkIntRefuteRoot` soundness |
| role automaton | `buildCertifiedRoleAuto` | `certifyRoleAutoSound` | `certifyRoleAutoSound_sound` |
| Horn-SHIQ saturation | HornCB | `checkCBSound`, `checkCBCanonicalModel` | `checkCBSound_holds`, `checkCBCanonicalModel_sound` |

Parallel schedules are handled the same way: theorems like `classifyCoupled_workers_eq` prove the result does not depend on the worker count.

## Strategy

`Strategy/` decides *how* to answer. The `Sabrina.Strategy` record (`Strategy/Config.lean`) holds:

- **engine selection:** `useParallelEL`, `useCoupled`, `useSaturation`, `useHorn`. The exact tableau is always the final, complete fallback;
- **thresholds:** `hornCriticalRatio`, `modelSeedMaxAxioms`;
- **`v5 : CoupledParams`** (`Engines/Coupled/Params.lean`): SAT and UNSAT budgets, escalation levels, local-node cap, critical-ABox and ABox-refutation budgets, cache warm-up size, shared-model seeds, and tasks per worker.

`CoupledParams` lives in layer 3 so that engines and procedures can take it without importing the Strategy layer; the Strategy record owns one and passes it down. Defaults are exactly the v1.3.0 constants. The record is exposed as `--strategy <preset>`, `--budget key=value,...` and a `"strategy"` JSON object (CLI_USAGE.md). Procedure theorems are stated for every parameter value (`classifyCoupled_sound_complete` takes any `params`), so no choice can change correctness.

Policy: a strategy never gives up early. When a budget runs out it escalates or switches engine; it never turns a slow case into `UNSUPPORTED`.

## Observability

`Observability/Trace.lean` (layer 0) is the only place that prints diagnostics:

| Function | Purpose |
|---|---|
| `timed name k fields` | runs `k ()` and reports its wall time plus `fields` of the result |
| `emit name fields k` | reports a point event (a decision or counters) |
| `profileLine line k` | the legacy `--profile-pairs` text lines, byte-identical because benchmark scripts parse them |
| `stageIO` | the IO-level version of `timed` |

All of them are *logically* `k ()`: `timed_eq`, `emit_eq` and `profileLine_eq` hold by `rfl`, and printing happens only in their `implemented_by` runtime versions. Wrapping code in them therefore changes no theorem. Tracing is off unless `--trace` is given. Events are JSON lines on stderr, for example:

```
{"trace":"v5.saturate","ms":391,"nodes":4346,"critical":72,"inconsistent":false}
```

The certified `classifyCoupled` stays exactly as proved. The pipeline runs `classifyCoupledTraced`, a copy with stage events (absorb, normalize, core build, saturation, core and closure certification, critical-ABox resolution, context certification, shared models, per-class phase). `classifyCoupledTraced_eq` proves it equal to `classifyCoupled` by `rfl`, so what runs is provably what was verified. The pipeline reports each engine attempt (`pipeline.fast_el`, `pipeline.v5`, `pipeline.saturation`, `pipeline.horn`, `pipeline.tableau`); the CLI reports `read`, `parse`, `materialize.*` and `render`; the untrusted critical-ABox search reports each round.

`sabrina-dev` (`WorkspaceCLI/SabrinaDev.lean`, built by default) replaces the private V5 diagnostic tool:

- `stages <file>`: classification with tracing on;
- `materialize <file>`: materialization with tracing on;
- `saturation <file>`: the V2 saturation report;
- `critical <file>`: the named classes the saturation leaves critical;
- `class <file> <IRI>`: the untrusted V5 SAT and UNSAT searches for one class at escalating budgets, each attempt with its time and outcome.

## Adding an engine

1. Put it under `Engines/`. It needs no proofs, but it must not import Procedures, Strategy, Services or CLI.
2. Make it produce an existing certificate type, or add a new certificate plus a Kernel checker with its theorem.
3. Wire it into a procedure through the pattern above, and let the Strategy choose it.
4. Run the gates:
   - `lake build`
   - `lake build SabrinaTests LogicTests`
   - `python3 scripts/verify_axioms.py`
   - `python3 scripts/check_layers.py`
   - `python3 scripts/check_trust.py`
   - `python3 benchmarks/w3c-owl2-conformance/run_w3c_conformance.py` (42/42)

## Module path changes (v1.3.0 → modular layout)

Only module paths moved. Namespaces and declaration names did not, so `open` lines, theorem names and the axiom audit's theorem list are unchanged.

| Old module prefix | New module prefix |
|---|---|
| `Sabrina.OWL2.Core` | `Sabrina.Semantics.OWL2` |
| `Sabrina.OWL2.Data` (except `DataCertificates`) | `Sabrina.Semantics.Data` |
| `Sabrina.OWL2.Data.DataCertificates` | `Sabrina.Kernel.Data.DataCertificates` |
| `Sabrina.OWL2.Rules.SWRL`, `.SWRLBuiltins` | `Sabrina.Semantics.Rules.SWRL`, `.SWRLBuiltins` |
| `Sabrina.OWL2.Tableau.SROIQD.Semantics`, `.ConceptHash` | `Sabrina.Semantics.SROIQD.Semantics`, `.ConceptHash` |
| `Sabrina.OWL2.IO` | `Sabrina.Frontend.IO` |
| `Sabrina.OWL2.Preprocess` | `Sabrina.Frontend.Preprocess` |
| `Sabrina.OWL2.Verification` | `Sabrina.Kernel` |
| `Sabrina.OWL2.Saturation` | `Sabrina.Engines.Saturation` |
| `Sabrina.OWL2.Tableau.V5.Search` | `Sabrina.Engines.Coupled.Search` |
| `Sabrina.OWL2.Tableau` (rest) | `Sabrina.Engines.Tableau` |
| `Sabrina.OWL2.Legacy` | `Sabrina.Engines.CompletionGraph` |
| `Sabrina.OWL2.Classification.{Hierarchy, SaturationClassifier, CoupledClassifier}` | `Sabrina.Procedures.Classification.*` |
| `Sabrina.OWL2.Classification.Pipeline` | `Sabrina.Strategy.Pipeline` |
| `Sabrina.OWL2.Classification.Justification` | `Sabrina.Services.Explain.Justification` |
| `Sabrina.OWL2.ABox` | `Sabrina.Services.ABox` |
| `Sabrina.OWL2.Rules` (rest) | `Sabrina.Services.Rules` |
