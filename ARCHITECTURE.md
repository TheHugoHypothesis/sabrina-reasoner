# SABRINA architecture

SABRINA is an OWL 2 DL and DL-safe SWRL reasoner written in Lean 4. This document describes how the code is organized, where the specification and the main theorems live, and what has to be trusted for an answer to be correct.

## The guarantee

An answer marked `lean_verified: true` comes from a runtime function that has a correctness theorem, proved in Lean, against the OWL 2 Direct Semantics. Two kinds of code reach such an answer:

- **Proved code**: calculi and decision procedures whose output is correct by theorem, whatever the input.
- **Certified code**: untrusted search engines whose output is a certificate. A checker with a soundness theorem accepts or rejects it, and only accepted certificates are used.

The rule behind the design: **search where you like, but trust only checkers.** Engines may use any heuristic, budget or parallel schedule. Correctness theorems depend only on a checker returning `true`. So engines and strategies can change without re-proving anything, as long as they keep producing certificates the checkers accept.

When a check the proofs need fails, the answer is still returned, marked `lean_verified: false`. A failed proof check never costs an input its answer.

## Trusted computing base

What must be correct for a `lean_verified` answer to be correct:

| Component | Where | Why it is trusted | What supports it |
|---|---|---|---|
| Lean's kernel and three axioms | toolchain (`lean-toolchain`) | Checks every proof. | Only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no custom `axiom`, no `native_decide` (so no `Lean.ofReduceBool`). Enforced by `scripts/verify_axioms.py`. |
| The specification | `Semantics/` | Theorems are only as meaningful as the definitions they are stated against. | Written to follow the W3C OWL 2 Direct Semantics and the SWRL submission. The W3C OWL 2 conformance gate runs in CI. Datatype lexical spaces are proved against independent formulations (`Semantics/Data/Datatypes/StandardsCorrespondence`, `XMLCorrespondence`, `RegexGrammarCorrespondence`). |
| Parsers | `Frontend/IO/` (`parseRDFXML`, `parseTurtle`, `mapRDFGraph`, syntax detection, import resolution) | Theorems are stated over the parsed `Ontology`, not the input text. A parser bug changes the question without any proof noticing. The `.ofn` reader `FunctionalSyntaxFast.parseDocumentWithId` is now total and proved equivalent to the reference `.ofn` parser `FunctionalSyntax.parseDocumentWithId` for every input string and worker count (`parseDocumentWithId_ok_iff`), and thereby sound and complete (up to `iriExpansionBudget`) against the independent grammar `FunctionalSyntaxSpec.Reads` / `Denotes`. Still trusted (unproved): reading files from disk and UTF-8 decoding, RDF/XML (`parseRDFXML`), Turtle (`parseTurtle`), the RDF-to-OWL mapping (`mapRDFGraph`), syntax detection, import loading, CLI glue, and the `lean_verified` label's connection to parsing. | Fast and reference `.ofn` parser proofs (`Proofs/Frontend/IO/FunctionalSyntaxFastComplete.lean`, `Proofs/Frontend/IO/FunctionalSyntaxComplete.lean`), encode/decode round trips (`decodeOntology_encodeOntology`, `parseRDFList_encodeRDFListWith`), kernel-checked RDF mapping round trips on fixed instances (`owl2_rdf_mapping_roundtrip_correspondence`, `owl2_rdf_swrl_roundtrip`), the W3C conformance gate. In CI and nightly (benchmarks/parser-conformance): the W3C RDF Turtle and RDF/XML suites, OWL cross-syntax and rdflib comparisons, generated round-trip and metamorphic tests, mutation fuzzing and a scaling check, and regression fixtures. |
| CLI glue | `CLI/`, `WorkspaceCLI/` | Prepares the parsed document (drops SQWRL queries, applies the SWRL profile) and renders JSON and output files. That is not proved. | The verdict and `lean_verified` are proved to match: both are printed from one `Claim`, and `lean_verified: true` needs a proof of `Claim.Holds` for that verdict and document (`CLI/Claim.lean`, routes in `CLI/Routes.lean` and `CLI/LiveRoutes.lean`), so a wrong label does not compile. `scripts/check_trust.py` rejects any other CLI code that writes these fields. |
| Compiler and runtime | Lean compiler, C compiler, Lean runtime | Binaries run compiled code, not the kernel's reduction. | Standard Lean toolchain. Runtime replacements inside SABRINA are limited and proved where Lean allows: `@[csimp]` lemmas (proved equal to the reference definition); `implemented_by` only in `Observability/Trace` (`timed_eq` and `emit_eq` show the logical definition is `k ()`); `withPtrEq` pointer-equality shortcuts with an extensional fallback. |
| Parallel runtime | `Task.spawn` | Parallel schedules rely on Lean's task semantics. | Worker-count invariance is proved where results are combined: `classifyCoupled_workers_eq`, `runHornCB_workers_eq`, `explainMinimal_workers_eq`, and others. |

What is **not** trusted: everything under `Engines/`, every choice the `Strategy` makes (engine, budget, order, thresholds), the module partition, the critical-ABox search, model seeds and caches. A wrong engine result is rejected by a checker or caught by a fallback; it cannot produce a wrong verified answer.

`partial def` is used in parsers, engines, the pipeline runtime and the CLI (none in `Kernel/`). A `partial def` is opaque to proofs, so a theorem about a function that calls one can only use what a checker established about its output.

### Automated checks of the trust boundary

| Script | Checks |
|---|---|
| `scripts/verify_axioms.py` | The axioms behind every headline theorem (about 300, listed in the script); no `sorry`, `admit` or custom `axiom` in any source file. |
| `scripts/check_layers.py` | The import rules below: no upward import, Observability imports nothing, no `Sabrina` module imports `SabrinaExamples`, and only the modules listed in the script import proofs. |
| `scripts/check_trust.py` | From every headline theorem and every Kernel theorem, it follows the statements of all constants reached and the proofs of all theorems reached. It fails if it reaches a theorem declared in a certified-engine module (`Engines/Coupled`), including the equation lemmas Lean generates when a proof unfolds an engine definition. A second pass checks that the full closure of every Kernel theorem, definitions included, contains nothing from `Engines/`, Procedures, Strategy, Services or CLI. Limitation: unfolding by `rfl` or `decide` leaves no constant behind and would escape this check. |
| `scripts/regression_gate.py`, `benchmarks/w3c-owl2-conformance/run_w3c_conformance.py` | End-to-end answers on a fixed corpus and the W3C OWL 2 DL tests. |
| `scripts/bump_version.py --check` | The version numbers in both lakefiles, `CITATION.cff` and the package README agree. |
| `scripts/check_doc_names.py` | Every code name and path quoted in README, ROADMAP, ARCHITECTURE and CLI_USAGE still exists in the code (a word check: it catches renamed and deleted names, not wrong descriptions). |

CI (`.github/workflows/ci.yml`) runs all of them except `regression_gate.py`, which needs the external benchmark corpus and runs locally, plus `lake build` and `lake build SabrinaTests`, on every push to `main` and every pull request. A new push cancels the run it supersedes. `nightly.yml` runs the full W3C OWL 2 test suite (350 runs) every night and fails on any wrong answer.

## The specification

All in `packages/sabrina/Sabrina/Semantics/`, namespace `Sabrina.OWL2` unless noted.

| Concept | Lean | File |
|---|---|---|
| Syntax | `ClassExpr`, `Axiom`, `Ontology := List Axiom` | `OWL2/Syntax.lean` |
| Interpretations | `Interpretation d` (over a datatype map `d`) | `OWL2/DirectSemantics.lean` |
| Truth | `classHolds`, `axiomHolds`, `satisfies`, `models` | `OWL2/DirectSemantics.lean` |
| Consistency, entailment | `Satisfiable d o`, `Entails d o q` | `OWL2/DirectSemantics.lean` |
| Datatype maps | `realDatatypeMap` (the OWL 2 map; `owl:real` contains every real); `datatypeMap` (the decidable map the engines use; differs only on irrational `owl:real` values) | `Data/Datatypes/RealDatatype.lean`, `Data/Datatypes.lean` |
| Classification, realization | `HierarchyCorrect d o classes hier`; agreement of the two maps `RealAgree o` | `OWL2/RealHierarchy.lean`, `OWL2/ClassHierarchy.lean` |
| Query entailment | entailment by exact negation | `OWL2/QueryEntailment.lean` |
| Typing and OWL 2 DL restrictions | entity typing, structural restrictions | `OWL2/StrictTyping.lean`, `OWL2/WellFormed.lean` |
| Independent W3C OWL 2 DL validity | `SpecDL.OWL2DL`, `SpecDL.OWL2DLRegular` (directly from W3C OWL 2 Structural Specification §§2.4, 4, 5–9, 11) | `OWL2/SpecDL.lean` |
| SWRL | `satisfiesDLSafeRule`, `SatisfiableWithRules`, `EntailsWithRules`; built-ins `realBuiltinSem` | `Rules/SWRL.lean`, `Rules/SWRLBuiltins.lean` |
| SWRLTab meta built-ins | `satisfiesRule` (stratified) | `Rules/SWRLTab.lean` |
| Profiles | `DLProfile` (`owl2-dl`, `owl2-dl-strict`), `SWRLProfile` (`dl-safe`, `bounded-successor`, `swrltab`) | `Rules/Profile.lean` |

The official semantics is `realDatatypeMap` with `realBuiltinSem`. Engines decide under `datatypeMap`, and transfer lemmas connect the two:

- `satisfiable_real_iff`, `entails_real_iff` (`OWL2/RealTransfer.lean`) and their variants after unfolding datatype definitions: the maps agree on real-free inputs.
- `satisfiable_real_iff_wider`, `entails_subClass_real_iff_wider` (`Calculi/Tableau/SROIQD/Termination/RealWiderTransfer.lean`): agreement through the wider data encoding when `owl:real` atoms are present.
- `RealAgree.of_wider` and `HierarchyCorrect.toReal`: lift a hierarchy proved under `datatypeMap` to `realDatatypeMap`.
- `satisfiableWithRules_real_iff`, `entailsWithRules_real_iff` (`Rules/`): the same for rules with real-safe built-ins.

Every claim the CLI prints is stated for the official semantics, so `real_semantics_certified` is `true` exactly when the answer is proved.

## Layers

Code lives under `packages/sabrina/Sabrina/`, proofs under `packages/sabrina/Proofs/`. A module imports only its own layer or lower ones.

The two trees mirror each other: the theorems about `Sabrina/Kernel/SatCheck.lean` are in `Proofs/Kernel/SatCheck.lean`, in the same namespace and the same layer. In the tables below, a file listed for a theorem is relative to `Proofs/` and a file listed for a definition is relative to `Sabrina/`. `Proofs.lean` imports every proof module, so the default build checks them all. A theorem stays with the code only when a definition in that file needs it: to end a recursion, as a `@[csimp]` or `@[simp]` lemma, or because the function returns its result together with a proof (the tableau's search states, the CLI's `Claim`).

| Layer | Folder | Trusted? | Contents |
|---|---|---|---|
| 0 | `Observability/` | no (pure) | Structured tracing and stage timings. Imports nothing from SABRINA. |
| 1 | `Logics/` | proved | Description-logic theory: `ALC` and `ALCHI` checkers, `ALCH` role hierarchies, `Graded` cardinality, `RoleChains` regularity and path automata. |
| 1 | `Semantics/` | **specification** | See above. |
| 1 | `Frontend/` | `.ofn` parsers proved; RDF/Turtle parsers trusted; preprocessing proved | `IO/`: functional syntax (`FunctionalSyntax`, `FunctionalSyntaxFast` — total and proved against `FunctionalSyntaxSpec.Reads` / `Denotes`), RDF/XML, Turtle, the W3C RDF-to-structural mapping, import catalogs. `Preprocess/`: normalization, absorption, interning, locality modules, each proved to preserve meaning. |
| 2 | `Calculi/` | proved | Calculi correct by theorem: global saturation (`Saturation/Graph`, role automata `RoleAuto`), EL completion (`Saturation/EL`, `ParallelEL`), consequence-based Horn-SHIQ saturation (`Saturation/Horn`), the SROIQ(D) tableau and its datatype solvers (`Tableau/`). |
| 3 | `Kernel/` | **proved checkers** | Certificate checkers with soundness and completeness theorems (next section). |
| 4 | `Engines/` | **untrusted** | Search with no correctness proof: the saturation-coupled tableau (`Coupled/`). Every result goes through a Kernel checker. |
| 5 | `Procedures/` | proved (thin) | Run engines, check their output with the Kernel, state the correctness theorem: classification (`Classification/`), strict OWL 2 DL validation (`Validation/`). |
| 6 | `Strategy/` | choices untrusted; runtime theorems proved | `Config.lean` (the `Strategy` record), `Pipeline/` (routing, fallbacks, and the end-to-end runtime theorems). |
| 7 | `Services/` | proved (thin reductions) | Materialization (`ABox/`), SWRL reductions (`Rules/`), explanations (`Explain/`). |
| 8 | `CLI/` | trusted glue | Command line, sessions, JSON responses. |

Two libraries sit outside the layers. `packages/sabrina/tests/` (`SabrinaTests`) holds unit tests. `packages/sabrina/examples/` (`SabrinaExamples`) holds worked examples: proofs and `#guard` checks about concrete ontologies. Both may import any layer; nothing in `Sabrina` imports them. `Verification.lean` at the repository root imports `Sabrina`, both libraries and the proof-only modules no executable needs, so `lake build` checks everything.

The executables (`WorkspaceCLI/`): `sabrina-query`, `sabrina-session`, `sabrina-dev` (diagnostics) and `sabrina-diff-rdfxml`.

### Calculi and engines

- **Calculi** (layer 2) are proved: their answers are correct by theorem. The Kernel builds on them: its checkers are stated over saturation states, and refutation trees close data clashes with the proved datatype solver. Changing a calculus means re-proving it.
- **Engines** (layer 4) are certified: nothing they compute is trusted until a Kernel checker accepts it. They sit above the Kernel, so no checker can depend on them.

## Certificates and checkers

Every certified path has three parts:

```lean
-- 1. A certificate: plain data, produced by an untrusted engine.
-- 2. A checker: total, executable, Bool-valued.
def check (input : Problem) (c : Cert) : Bool
-- 3. Its theorem, stated against the Semantics layer only.
theorem check_sound (h : check input c = true) : Spec input c
```

and a procedure has the shape:

```lean
def procedure (input) (s : Strategy) : Option Answer :=
  match engine s input with            -- untrusted, any heuristic
  | some c => if check input c then some (answerOf c) else fallback s input
  | none   => fallback s input

theorem procedure_correct : procedure input s = some a → Correct input a
  -- proved from check_sound; the engine is never unfolded except to name its output
```

The checkers:

| Certificate | Produced by | Checker | Theorem | File |
|---|---|---|---|---|
| Closed saturation graph `(state, critical)` | global saturation | `certifySatClosed` | `certifySatClosed_sound`, `unravel_models` | `Kernel/SaturationCompleteness/` |
| Saturation derivation log | global saturation | `checkSatLog` | `checkSatLog_sound` | `Kernel/SatCheck.lean` |
| Local model `LocalGraph` | `searchSatCoupled` and the shared and critical-ABox model builders | `checkLocalModel` | `checkLocalModel_sound_at`, `checkLocalModel_sat_and_nonEntails_at` | `Kernel/LocalModelCheck/` |
| Refutation tree `IntRefute` | `proveUnsatCoupled` | `checkIntRefuteRoot` | `checkIntRefute_sound` | `Kernel/RefutationCheck.lean` |
| Grafted saturation state | coupled search | (decided in the Kernel) | `graftStateWithNodeOf` lemmas | `Kernel/SaturationGraft.lean` |
| Data-constraint certificate | datatype solver | `DataCertificates.check` | `check_sound` | `Kernel/Data/DataCertificates.lean` |
| Role automaton | `buildCertifiedRoleAuto` | `certifyRoleAutoSound` | `certifyRoleAutoSound_sound` | `Calculi/Saturation/RoleAuto.lean` |
| EL saturation and canonical model | parallel EL | `checkCertSound`, `checkCanonicalModel` | `checkCertSound_entails_sub`, `checkCanonicalModel_sound` | `Calculi/Saturation/ParallelEL.lean` |
| Horn-SHIQ saturation and canonical models | HornCB | `checkCBSound`, `checkCBCanonicalModel` | `checkCBSound_holds`, `checkCBCanonicalModel_sound`, … | `Calculi/Saturation/Horn/` |
| ALC and graded models and evidence | `Logics/` searches | `checkModel`, `checkEvidence` | `checkModel_sound`, `checkEvidence_sound` | `Logics/ALC/Certificates.lean`, `Logics/Graded/Search.lean` |

The exact SROIQ(D) tableau (`Calculi/Tableau/SROIQD/`) is the complete fallback. `decideSROIQBool_ontology_iff` (`Termination/SROIQDecidable.lean`) states that it decides `Satisfiable datatypeMap o` on the normalized ontology.

## From request to answer

```
input text
  │  Frontend/IO: parseDocument (OFN) · parseRDFXML / parseTurtle + mapRDFGraph      [trusted]
  ▼
Ontology (+ SWRL rules)
  │  CLI/SWRLProfiles: apply the SWRL profile; Procedures/Validation: strict OWL 2 DL checks
  │  Frontend/Preprocess: normalizeWithDefs, absorption, extractBotModuleFast         [proved]
  ▼
Strategy/Pipeline/Runtime: choose engines per the Strategy                              [untrusted choice]
  │  ParallelEL → coupled saturation+tableau → global saturation → HornCB
  │  → classifyTableauFallback (exact tableau)                                          [proved or certified]
  ▼
result with a theorem
  │  CLI: Claim + proof → verdict and lean_verified                                     [proved]
  │  render JSON or the output file                                                     [trusted]
  ▼
response
```

The end-to-end theorems, one per service:

| Service | Runtime function | Theorem | File |
|---|---|---|---|
| Consistency | `consistencyFastRuntime` | `consistencyFastRuntime_correct` | `Strategy/Pipeline/FastRuntimeSound.lean` |
| Classification | `classifyOntologyFastRuntime` | `classifyOntologyFastRuntime_correct`: `HierarchyCorrect realDatatypeMap` given `RealAgree` | `Strategy/Pipeline/FastRuntimeSound.lean` |
| Classification & consistency totality (strict OWL 2 DL) | `classifyOntologyFastRuntime`, `consistencyFastRuntime` | `classifyOntologyFastRuntime_isSome_of_strict`, `classifyOntologyFastRuntime_exists_correct_of_strict`, `consistencyFastRuntime_isSome_of_strict`, `consistencyFastRuntime_exists_correct_of_strict`: always returns an exact answer under `realDatatypeMap` for every strategy, worker count and output signature (says nothing about time or memory) | `Strategy/Pipeline/FastRuntimeComplete.lean` |
| Classification & consistency totality (W3C OWL 2 DL spec) | `classifyOntologyFastRuntime`, `consistencyFastRuntime` | `admitted_of_spec`, `classifyOntologyFastRuntime_exists_correct_of_spec`, `consistencyFastRuntime_exists_correct_of_spec`: always returns an exact answer under `realDatatypeMap` from `OWL2DLRegular` (under three temporary hypotheses; says nothing about time or memory) | `Procedures/Validation/SpecDL.lean`, `Strategy/Pipeline/FastRuntimeComplete.lean` |
| Printed classification | `ClassHierarchy.answer` | `answer_correct`: class list, equivalence groups, direct parents and counts exact and duplicate-free (`AnswerCorrect`) | `Procedures/Classification/Taxonomy.lean` |
| Exact fallback classification | `classifyTableauFallback` | `classifyTableauFallback_correct` | `Strategy/Pipeline/FallbackSound.lean` |
| Coupled classification | `classifyCoupled` | `classifyCoupled_sound_complete` (for every `CoupledParams`), `classifyCoupled_workers_eq` | `Procedures/Classification/CoupledClassifier.lean` |
| Realization | `realizeFromHierarchyWithModelRuntime` | `realizeFromHierarchyWithModelRuntime_correct` | `Strategy/Pipeline/RealizeSound.lean` |
| Query entailment | `decideRealExtendedQuery` | `decideRealExtendedQuery_sound` | `Calculi/Tableau/SROIQD/Termination/ExtendedQueryDecision.lean` |
| Materialization, no rules | `materializeRuleFreePipeline` | `materializeRuleFreePipeline_sound_complete`: every written axiom is entailed; `MaterializeCoreComplete` (every entailed hierarchy axiom follows from the hierarchy facts of input and output, `Semantics/OWL2/HierarchyFacts.lean`); `MaterializeComplete` when `assertionsComplete` | `Services/ABox/MaterializeComplete.lean` |
| Materialization, DL-safe SWRL | `materializeDLSafeSWRLPipeline` | `materializeDLSafeSWRL_sound_complete` (`SWRLCoreComplete`, over hierarchy facts) | `Services/ABox/SWRLMaterialize.lean` |
| Realization with SWRL rules | `realizeLowered` | `realizeLowered_correct`: types and direct types exact for the ontology with its rules on every route, ABox abstraction included, when `loweringExact` holds | `Services/ABox/SWRLAbstraction.lean` |
| Materialization, abstraction before lowering the rules | `materializeRuleSummary` | `materializeRuleSummary_sound`, `materializeRuleSummary_complete` | `Services/ABox/SWRLAbstraction.lean` |
| Materialization, other rule profiles | `materializeLoweredRules` | `materializeLoweredRules_sound`: verdict exact, every written axiom `loweredTransfers` accepts is entailed; completeness not claimed | `Services/ABox/SWRLMaterialize.lean` |
| Materialization, DL-safe SWRL, any grounding | `materializeCertified` | `materializeCertified_sound_complete` (reach or refute: `reachSet_sound`, `not_entails_of_model`) | `Services/ABox/MaterializeCertify.lean` |
| Rules that read data values nobody asserted | `openDecide`, `openClassify`, `openRealize`, `openMaterialize` | `openDecide_sat_sound`, `openDecide_unsat_sound`, `openClassify_correct`, `openRealize_correct`, `openMaterialize_correct` | `Services/Rules/SWRLReduction/OpenSearch.lean`, `Services/ABox/OpenServices.lean` |
| Datatype definitions with rules that read data values nobody asserted | `ruledForm` | `unfoldRuled_sat_iff`, `ent_unfoldRuled_iff` | `Services/Rules/SWRLReduction/RuledForm.lean` |
| `owl:real`, datatype definitions and `owl:topDataProperty` with rules on an exact grounding | (semantics) | `satisfiableWithRules_real_iff_ground`, `entailsWithRules_real_iff_ground` | `Semantics/Rules/RealTransferGround.lean` |
| Classification with DL-safe rules, between two classifications without them | `classifyBetween` | `beside_of_entailsWithRules`: rules that are consistent with the ontology add no named subsumption beyond its part without individuals; `classifyBetween_correct` | `Services/Rules/SWRLReduction/Between.lean`, `Semantics/Rules/SideBySide.lean` |
| SWRL reasoning | `lowerRulesGuarded`, `decideWithSWRLDataCegar` | `lowered_sat_iff`, `cegarLoop_sound`, `classifyWithRulesAt_correct`, … | `Services/Rules/SWRLReduction/` |
| SWRLTab | `expandRule` | `expandRule_iff`, given a correct subsumption table | `Services/Rules/SWRLTabExpand.lean` |
| Explanations: every listed set is a justification, and `justifications_complete` means every one is listed | `explainEntailmentRuntime`, `explainInconsistencyRuntime`; with rules `explainRuleEntailment`, `explainRuleInconsistency` | `explainEntailmentRuntime_correct`, `explainInconsistencyRuntime_correct`; `explainRuleEntailment_correct`, `explainRuleInconsistency_correct` | `Services/Explain/` |
| Entailment of a whole conclusion ontology, group by group | `rollUpGroup?` | `entails_iff_groups`, `rollUpGroup?_entails`; with rules `entailsWithRules_iff_groups`, `rollUpGroup?_entailsWithRules` | `Semantics/OWL2/ConclusionEntailment.lean`, `Semantics/Rules/ConclusionEntailment.lean` |
| Locality modules | `extractBotModuleFast` | `extractBotModuleFast_entails_iff`, `extractBotModuleFast_sat_iff` | `Frontend/Preprocess/Locality.lean` |
| Functional-syntax fast parser | `FunctionalSyntaxFast.parseDocumentWithId`, `FunctionalSyntaxFast.parseDocument` | `parseDocumentWithId_ok_iff`, `parseDocumentWithId_sound`, `parseDocumentWithId_complete_or_budget`, `parseDocumentWithId_of_Denotes_or_budget`, `parseDocument_ok_iff` (for every input string and worker count, against `FunctionalSyntax.parseDocumentWithId` and `FunctionalSyntaxSpec.Reads` / `Denotes`) | `Frontend/IO/FunctionalSyntaxFastComplete.lean` |
| Functional-syntax reference parser | `FunctionalSyntax.parseDocumentUnbounded`, `FunctionalSyntax.parseDocumentWithId` | `parseDocumentUnbounded_iff`, `parseDocumentUnbounded_of_Denotes`, `parseDocumentWithId_sound`, `parseDocumentWithId_complete_or_budget` (against `FunctionalSyntaxSpec.Reads` and `Denotes`) | `Frontend/IO/FunctionalSyntaxComplete.lean` |
| Strict OWL 2 DL | `checkStrictOWL2DL` | `checkStrictOWL2DL_iff` | `Procedures/Validation/StrictOWL2DL.lean` |

The full list of headline theorems is `HEADLINE_THEOREMS` in `scripts/verify_axioms.py`.

## Strategy and profiles

A **strategy** decides how to answer and never changes the answer. The `Strategy` record (`Strategy/Config.lean`) holds engine switches (`useParallelEL`, `useCoupled`, `useSaturation`, `useHorn`), thresholds, and `coupled : CoupledParams` (`Engines/Coupled/Params.lean`: SAT and UNSAT budgets, escalation levels, node caps, cache and seed sizes, tasks per worker). Procedure theorems hold for every strategy and every parameter value. The CLI exposes it as `--strategy <preset>`, `--budget key=value,...` and a `"strategy"` JSON object (CLI_USAGE.md). A strategy never gives up early: when a budget runs out it escalates or switches engine, and the exact tableau is always the last step.

A **profile** decides what the question means, so it is never part of `Strategy`. `DLProfile` selects plain or strict OWL 2 DL. `SWRLProfile` selects the rule semantics: `dl-safe` and `bounded-successor` share `satisfiesDLSafeRule` and differ only in which procedures may decide it; `swrltab` adds the SWRLTab meta built-ins, reduced to DL-safe rules by `Services/Rules/SWRLTabExpand.lean`. The CLI echoes both profiles in each response's `scope`.

## Observability

`Observability/Trace.lean` is the only module that prints diagnostics. `timed` and `emit` are logically `k ()` (`timed_eq` and `emit_eq` hold by `rfl`); printing happens only in their `implemented_by` versions, so tracing changes no theorem. Tracing is off unless `--trace` is given; events are JSON lines on stderr:

```
{"trace":"coupled.saturate","ms":391,"nodes":4346,"critical":72,"inconsistent":false}
```

The theorems are about the traced functions themselves (`classifyCoupled` and the others carry the stage events), so what runs is what was verified. `sabrina-dev` (`WorkspaceCLI/SabrinaDev.lean`) exposes the diagnostics: `stages`, `materialize`, `saturation`, `critical` and `class` (CLI_USAGE.md, Pattern 8).

## Import rules

Enforced by `scripts/check_layers.py`:

1. A module imports only its own layer or lower layers. There is no allow-list.
2. Observability imports nothing from SABRINA.
3. No `Sabrina` module imports `SabrinaExamples`.
4. A proof module `Proofs.X` counts as layer of `Sabrina.X`. A `Sabrina` module imports `Proofs` only if it is in `PROOF_CARRYING` in the script: its definitions use those theorems.
5. `Proofs.lean` imports every proof module.

In particular the Kernel never imports an engine, a procedure, the strategy, a service or the CLI.

## Naming

Files, namespaces and declarations are named after the technique they implement or the check they perform, never after a roadmap item: `Coupled` for the coupling of tableau and saturation (Steigmiller and Glimm, JAIR 54, 2015), `HornCB` for consequence-based Horn-SHIQ saturation, `ParallelEL` for the parallel EL completion, `LocalModelCheck` and `RefutationCheck` for the checkers. Docstrings cite the technique or paper. Folders name the layer; namespaces (`Sabrina.OWL2.*`) name the logic and technique and do not follow the folders.

## Adding an engine

1. Put it under `Engines/`. It needs no proofs, but it must not import Procedures, Strategy, Services or CLI.
2. Make it produce an existing certificate type, or add a new certificate with a Kernel checker and its soundness theorem.
3. Wire it into a procedure with the pattern above, and add a switch or parameter to `Strategy` so the pipeline can choose it.
4. Run the gates: `lake build`, `lake build SabrinaTests`, `python3 scripts/verify_axioms.py`, `python3 scripts/check_layers.py`, `python3 scripts/check_trust.py`, `python3 scripts/regression_gate.py`, `python3 benchmarks/w3c-owl2-conformance/run_w3c_conformance.py`.
