# SABRINA architecture

SABRINA is an OWL 2 DL reasoner written in Lean 4. Every answer it marks `lean_verified` either comes from code with a correctness proof, or is a certificate that a proved checker accepted. When a check the proofs need fails, the answer is still returned, marked `lean_verified: false`: a proof check never costs an input its answer. All proofs build without `sorry` and use only `propext`, `Classical.choice` and `Quot.sound` (checked by `scripts/verify_axioms.py`).

The design rule: **search where you like, but trust only checkers.** Engines may use any heuristic, budget or parallel schedule. Correctness theorems only ever depend on a checker returning `true`. So engines and strategies can change freely without re-proving anything, as long as they keep producing certificates.

## Layers

Sources live under `packages/sabrina/Sabrina/`. A module may import modules of its own layer or of lower layers only, with no exceptions.

| Layer | Folder | Trusted? | Contents |
|---|---|---|---|
| 0 | `Observability/` | no (pure) | Structured tracing and stage timings. Imports nothing from SABRINA, so any layer may use it. |
| 1 | `Logics/` | yes | Proved description-logic theory library: `ALC` and `ALCHI` checkers, `ALCH` role hierarchies, `Graded` cardinality, `RoleChains` regularity and path automata. |
| 1 | `Semantics/` | yes | The specification: OWL 2 syntax and direct semantics (`OWL2/`), classification and realization results with their reduction to satisfiability (`OWL2/ClassHierarchy`), query entailment by exact negation (`OWL2/QueryEntailment`), entity typing (`OWL2/StrictTyping`), datatypes and data ranges (`Data/`, including `rdf:XMLLiteral`), SWRL (`Rules/`), normalized-concept semantics (`SROIQD/`). |
| 1 | `Frontend/` | yes | Parsing and serialization (`IO/`: functional syntax, RDF/XML, Turtle), plus preprocessing proved to preserve meaning (`Preprocess/`: normalization, absorption, interning, locality modules). |
| 2 | `Calculi/` | yes: proved | Reasoning calculi with their own correctness proofs: global saturation (`Saturation/Graph`, role automata `RoleAuto`), EL completion (`Saturation/EL`, `ParallelEL`), consequence-based Horn-SHIQ saturation (`Saturation/Horn`), and the SROIQ(D) tableau with its datatype solvers (`Tableau/`). |
| 3 | `Kernel/` | **yes: the checkers** | Certificate checkers with soundness and completeness theorems: `certifySatClosed` and the unravelling lemma (`SaturationCompleteness`), saturation soundness (`SaturationSoundness`), local models (`LocalModelCheck`), refutation trees (`RefutationCheck`), grafting (`SaturationGraft`), and data certificates. |
| 4 | `Engines/` | **no: certified** | Search with no correctness proof; every answer is checked by the Kernel. The saturation-coupled tableau (`Coupled/`). |
| 5 | `Procedures/` | yes (thin) | Certified procedures: run engines, check the result with the Kernel, state the correctness theorem (`Classification/`: `SaturationClassifier`, `CoupledClassifier`, `Hierarchy`; `Validation/`: strict OWL 2 DL). |
| 6 | `Strategy/` | no | Chooses procedures, engines and their parameters (`Config`, `Pipeline/`: profile routing, fallbacks). Never affects correctness. |
| 7 | `Services/` | yes (thin reductions) | User-level tasks expressed as reductions to procedures: materialization (`ABox/`: `CoupledMaterialize`, `Materialize`, `IncrementalABox`), SWRL reductions (`Rules/`), explanations (`Explain/`). |
| 8 | `CLI/` | no | Command line, sessions, JSON responses. |

Outside the layers, in their own libraries: `packages/sabrina/tests/` (`SabrinaTests`, unit tests) and `packages/sabrina/examples/` (`SabrinaExamples`, worked examples of the decision procedures: proofs and `#guard` checks on concrete ontologies). Both may import any layer; nothing in `Sabrina` imports them. `Verification.lean` builds both.

### Calculi vs engines

- **Calculi** (layer 2) are proved: their answers are correct by theorem, whatever input they get. The Kernel builds on them: its checkers are stated over saturation states, and refutation trees close data clashes with the proved datatype-constraint solver. Changing a calculus means re-proving it. Turning the global saturation into a certified engine (emitting derivations for a Kernel checker) is a later ROADMAP step.
- **Engines** (layer 4) are certified: they may use any heuristic, budget or parallel schedule, and nothing they compute is trusted until a Kernel checker accepts it. They sit above the Kernel, so no checker can depend on them.

## Official semantics

The specification is OWL 2 Direct Semantics with the OWL 2 datatype map (`realDatatypeMap`, every real number in `owl:real`) and `realBuiltinSem` for SWRL built-ins. The engines decide the semantics under `datatypeMap`, which differs only on irrational values of `owl:real`. Two kinds of theorem connect them:

- **Transfer lemmas** (`Semantics/OWL2/RealTransfer`, `RealHierarchy`; `WiderData` for `owl:real` atoms): where an input passes a cheap syntactic check (real-free, real-free after unfolding datatype definitions, real-safe rules) or its wider data encoding succeeds, the two maps agree on consistency, named subsumptions and named class assertions (`RealAgree`).
- **End-to-end service theorems** (`Strategy/Pipeline/*Sound`, `Services/*/…Sound`, `Procedures/Classification/FastConsistencySound`): each runtime service is exact under `realDatatypeMap` given that agreement, or on every input where the engine is exact by itself (`fastConsistencyCheck_exact`, explanations, the exact query engines).

The CLI runs the checks once per document and reports the result as `real_semantics_certified`, set from the theorem of the service, or the query route, that answered. ROADMAP.md tabulates the coverage.

## Naming

Roadmap labels (V1–V6, W.x, milestone letters) name pieces of work, never code. Files, namespaces and declarations are named after the technique they implement or the check they perform: `Coupled` for the coupling of tableau and saturation (Steigmiller & Glimm, JAIR 54, 2015), `HornCB` for consequence-based Horn-SHIQ saturation, `ParallelEL` for the parallel EL completion, `LocalModelCheck` and `RefutationCheck` for the checkers. Docstrings cite the technique or paper. Folders name the layer; namespaces (`Sabrina.OWL2.*`) name the logic and technique and are independent of the folder.

## Import rules

Enforced by `scripts/check_layers.py` (run it next to `verify_axioms.py`; also in CI):

1. A module imports only its own layer or lower layers. Every upward import is an error; there is no allow-list.
2. Observability imports nothing from SABRINA.
3. No `Sabrina` module imports `SabrinaExamples`.

In particular the Kernel never imports an engine, a procedure, the strategy, a service or the CLI.

### Theorem-level check

`scripts/check_trust.py` checks proofs, where `check_layers.py` checks imports. It starts from every headline theorem of the axiom audit plus every theorem declared in a Kernel module. It follows statements (types) of all constants reached and proofs (values) of all theorems reached, treating definitions as opaque, and fails if it reaches any theorem declared in a certified-engine module (`Engines/Coupled`), including the equation lemmas Lean generates when a proof unfolds an engine definition. A passing run means no correctness proof reasons about what an untrusted engine computes: engines appear in statements only as producers of certificates. A second pass checks that the full closure of every Kernel theorem, definitions included, contains nothing from `Engines/`, Procedures, Strategy, Services or CLI.

Its first run found one real leak: the coupled procedures relied on `graftStateWithNodeOf_labelList_lt`, a lemma in the untrusted `Engines/Coupled/Search.lean`. Grafting decides the state the Kernel then certifies, so `graftStateWithNodeOf` and its lemmas moved to `Kernel/SaturationGraft.lean`.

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
| local model `LocalGraph` | `searchSatCoupled`, `buildSharedLocalModel`, `buildCritABoxModel` | `checkLocalModel`, `certLocalCertCtx` | `checkLocalModel_sound_at`, `checkLocalModel_sat_and_nonEntails_at` |
| refutation tree `IntRefute` | `proveUnsatCoupled` | `checkIntRefute` | `checkIntRefuteRoot` soundness |
| role automaton | `buildCertifiedRoleAuto` | `certifyRoleAutoSound` | `certifyRoleAutoSound_sound` |
| Horn-SHIQ saturation | HornCB | `checkCBSound`, `checkCBCanonicalModel` | `checkCBSound_holds`, `checkCBCanonicalModel_sound` |

Parallel schedules are handled the same way: theorems like `classifyCoupled_workers_eq` prove the result does not depend on the worker count.

## Strategy

`Strategy/` decides *how* to answer. The `Sabrina.Strategy` record (`Strategy/Config.lean`) holds:

- **engine selection:** `useParallelEL`, `useCoupled`, `useSaturation`, `useHorn`. The exact tableau is always the final, complete fallback;
- **thresholds:** `hornCriticalRatio`, `modelSeedMaxAxioms`;
- **`coupled : CoupledParams`** (`Engines/Coupled/Params.lean`): SAT and UNSAT budgets, escalation levels, local-node cap, critical-ABox and ABox-refutation budgets, cache warm-up size, shared-model seeds, and tasks per worker.

`CoupledParams` lives in `Engines/` so that engines and procedures can take it without importing the Strategy layer; the Strategy record owns one and passes it down. Defaults are exactly the v1.3.0 constants. The record is exposed as `--strategy <preset>`, `--budget key=value,...` and a `"strategy"` JSON object (CLI_USAGE.md). Procedure theorems are stated for every parameter value (`classifyCoupled_sound_complete` takes any `params`), so no choice can change correctness.

Policy: a strategy never gives up early. When a budget runs out it escalates or switches engine; it never turns a slow case into `UNSUPPORTED`.

## Profiles

A strategy decides *how* to answer; a profile decides *what the question means*. `Semantics/Rules/Profile.lean` defines `DLProfile` (`owl2-dl`, `owl2-dl-strict`) and `SWRLProfile` (`dl-safe`, `bounded-successor`, `swrltab`). Profiles are never part of `Strategy`, because they may change answers; the CLI echoes both in each response `scope`.

- `dl-safe` and `bounded-successor` share the DL-safe semantics (`satisfiesDLSafeRule`) and differ only in which procedures may decide it.
- `swrltab` adds the stratified semantics of the SWRLTab meta built-ins (`Semantics/Rules/SWRLTab.lean`, `satisfiesRule`). `Services/Rules/SWRLTabExpand.lean` reduces it to DL-safe rules; `expandRule_iff` proves the reduction exact given a subsumption table that is correct for the base ontology (`Context.Correct`), which is the relation `classifyOntologyWith_sound_complete` states for a classifier's output.
- `CLI/SWRLProfiles.lean` applies the selected profile to the parsed rules before reasoning: it rejects built-ins the profile gives no semantics to, and for `swrltab` classifies the base ontology once and expands the meta rules.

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
{"trace":"coupled.saturate","ms":391,"nodes":4346,"critical":72,"inconsistent":false}
```

The certified `classifyCoupled` stays exactly as proved. The pipeline runs `classifyCoupledTraced`, a copy with stage events (absorb, normalize, core build, saturation, core and closure certification, critical-ABox resolution, context certification, shared models, per-class phase). `classifyCoupledTraced_eq` proves it equal to `classifyCoupled` by `rfl`, so what runs is provably what was verified. The pipeline reports each engine attempt (`pipeline.parallel_el`, `pipeline.coupled`, `pipeline.saturation`, `pipeline.horn`, `pipeline.tableau`); the CLI reports `read`, `parse`, `materialize.*` and `render`; the untrusted critical-ABox search reports each round.

`sabrina-dev` (`WorkspaceCLI/SabrinaDev.lean`, built by default) is the developer diagnostics tool:

- `stages <file>`: classification with tracing on;
- `materialize <file>`: materialization with tracing on;
- `saturation <file>`: the global saturation report;
- `critical <file>`: the named classes the saturation leaves critical;
- `class <file> <IRI>`: the untrusted coupled SAT and UNSAT searches for one class at escalating budgets, each attempt with its time and outcome.

## Adding an engine

1. Put it under `Engines/`. It needs no proofs, but it must not import Procedures, Strategy, Services or CLI.
2. Make it produce an existing certificate type, or add a new certificate plus a Kernel checker with its theorem.
3. Wire it into a procedure through the pattern above, and let the Strategy choose it.
4. Run the gates:
   - `lake build`
   - `lake build SabrinaTests`
   - `python3 scripts/verify_axioms.py`
   - `python3 scripts/check_layers.py`
   - `python3 scripts/check_trust.py`
   - `python3 benchmarks/w3c-owl2-conformance/run_w3c_conformance.py` (44/44)
   - `python3 scripts/regression_gate.py` (15 structural canaries with time and memory budgets)

## Module path changes (v1.3.0 → current)

Paths moved and, where the old name was a roadmap stage, modules, namespaces and declarations were renamed. Other namespaces are unchanged.

| v1.3.0 module | Current module |
|---|---|
| `Sabrina.OWL2.Core.*` | `Sabrina.Semantics.OWL2.*` |
| `Sabrina.OWL2.Core.StrictOWL2DL` | `Sabrina.Procedures.Validation.StrictOWL2DL` |
| `Sabrina.OWL2.Data.*` (except `DataCertificates`) | `Sabrina.Semantics.Data.*` |
| `Sabrina.OWL2.Data.DataCertificates` | `Sabrina.Kernel.Data.DataCertificates` |
| `Sabrina.OWL2.Rules.SWRL`, `.SWRLBuiltins` | `Sabrina.Semantics.Rules.SWRL`, `.SWRLBuiltins` |
| `Sabrina.OWL2.Tableau.SROIQD.Semantics`, `.ConceptHash` | `Sabrina.Semantics.SROIQD.Semantics`, `.ConceptHash` |
| `Sabrina.OWL2.IO.*` | `Sabrina.Frontend.IO.*` |
| `Sabrina.OWL2.Preprocess.*` | `Sabrina.Frontend.Preprocess.*` |
| `Sabrina.OWL2.Verification.*` | `Sabrina.Kernel.*` |
| `Sabrina.OWL2.Verification.V5LocalModel`, `.V5Refute` | `Sabrina.Kernel.LocalModelCheck`, `.RefutationCheck` |
| `Sabrina.OWL2.Saturation.*` | `Sabrina.Calculi.Saturation.*` |
| `Sabrina.OWL2.Saturation.FastEL` | `Sabrina.Calculi.Saturation.ParallelEL` |
| `Sabrina.OWL2.Tableau.*` (rest) | `Sabrina.Calculi.Tableau.*` |
| `Sabrina.OWL2.Tableau.V5.Search` | `Sabrina.Engines.Coupled.Search` (graft lemmas: `Sabrina.Kernel.SaturationGraft`) |
| `Sabrina.OWL2.Legacy.*` | *(retired; replaced by exact per-class tableau fallback in `Sabrina.Strategy.Pipeline.Runtime`)* |
| `Sabrina.OWL2.Classification.Hierarchy` | `Sabrina.Procedures.Classification.Hierarchy` (result types: `Sabrina.Semantics.OWL2.ClassHierarchy`) |
| `Sabrina.OWL2.Classification.SaturationClassifier` | `Sabrina.Procedures.Classification.SaturationClassifier` |
| `Sabrina.OWL2.Classification.V5Classifier` | `Sabrina.Procedures.Classification.CoupledClassifier` |
| `Sabrina.OWL2.Classification.Pipeline.*` | `Sabrina.Strategy.Pipeline.*` |
| `Sabrina.OWL2.Classification.Justification` | `Sabrina.Services.Explain.Justification` |
| `Sabrina.OWL2.ABox.*` | `Sabrina.Services.ABox.*` |
| `Sabrina.OWL2.ABox.V5Materialize` | `Sabrina.Services.ABox.CoupledMaterialize` |
| `Sabrina.OWL2.Rules.*` (rest) | `Sabrina.Services.Rules.*` |

New modules from splits: `Semantics.OWL2.QueryEntailment` (from `ExactQueryDecision`), `Semantics.Data.Datatypes.XMLLiteral` (from `XMLLiteralValidation`), `Calculi.Tableau.SROIQD.OntologyQueries` (from `Normalize`), `Procedures.Validation.StrictTypedOWL2DL` (from `StrictTyping`).

| v1.3.0 name | Current name |
|---|---|
| namespace `Sabrina.OWL2.SatGraph.V5` | `Sabrina.OWL2.SatGraph.Coupled` |
| namespace `Sabrina.OWL2.V5Materialize` | `Sabrina.OWL2.CoupledMaterialize` |
| namespace `Sabrina.OWL2.FastCB` | `Sabrina.OWL2.HornCB` |
| namespace `Sabrina.OWL2.FastEL` | `Sabrina.OWL2.ParallelEL` |
| namespace `Sabrina.OWL2.FastClassification` | `Sabrina.OWL2.Classifiers` |
| namespace `Sabrina.OWL2.FastLocality` | `Sabrina.OWL2.ModuleExtraction` |
| `*V5*` / `*v5*` declarations (`classifyV5`, `V5SearchCtx`, `searchSatV5`, ...) | `*Coupled*` / `*coupled*` (`classifyCoupled`, `CoupledSearchCtx`, `searchSatCoupled`, ...) |
| `*FastCB*`, `*FastEL*` declarations (`runFastCB`, `classifyFastEL`, ...) | `*HornCB*`, `*ParallelEL*` |
| `legacy_*` wider-datatype atoms | `base_*` |
| `PathConsequences.buildLegacy` | `PathConsequences.buildFromChains` |
