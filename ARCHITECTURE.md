# SABRINA architecture

How the code is organized, what is proved, and what has to be trusted. [README.md](README.md) says what SABRINA does, and [ROADMAP.md](ROADMAP.md) what is missing.

## The idea

**Search however you like; trust only checkers.** Engines may use any heuristic, budget or parallel schedule. They hand over a certificate: a model, a refutation or a closed saturation. A small checker, proved correct in Lean, accepts or rejects it. Some procedures are proved directly and need no certificate.

So engines and strategies can change without proving anything again. When a check that the proofs need fails, the answer is still returned, marked `lean_verified: false`.

## What has to be trusted

For an answer with `lean_verified: true` to be correct, these must be correct:

| Component | What supports it |
|---|---|
| Lean's kernel, with `propext`, `Classical.choice` and `Quot.sound` | No `sorry`, no other axiom, no `native_decide` (`scripts/verify_axioms.py`) |
| The specification, `Semantics/` | Written after the W3C Direct Semantics and the SWRL submission. The W3C test suite passes |
| Reading RDF/XML and Turtle (`parseRDFXML`, `parseTurtle`), the mapping from RDF to OWL (`mapRDFGraph`), the choice of the format, and imports | W3C test suites, comparisons between syntaxes and with rdflib, round trips and fuzzing (`benchmarks/parser-conformance`) |
| Command line: preparing the document, writing JSON and files | The verdict and the label come from one `Claim`, and a label without a proof does not compile (`CLI/Claim.lean`) |
| The compilers and Lean's runtime, tasks included | Results are proved not to depend on the number of workers where they are combined, as in `classifyCoupled_workers_eq` |

Reading `.ofn` files is proved: `FunctionalSyntaxFast.parseDocumentWithId` returns exactly what the grammar `FunctionalSyntaxSpec.Reads` describes, for every text and every number of workers. It may refuse a document that expands beyond `iriExpansionBudget`. `Reads` is the strict W3C grammar `Denotes` plus five named extensions. For self-contained `.ofn` documents (no `Import(...)`, no rewritten restrictions, no dropped SQWRL queries, no SWRLTab meta-rule expansion, and no extra session assertions), `Claim.ofText` ties `lean_verified: true` and `text_verified: true` directly to the raw `.ofn` text via `FunctionalSyntaxFast.parseDocumentWithId_sound`; for other inputs `lean_verified` speaks about the parsed document and `text_verified` is `false`.

**Not trusted:** everything under `Engines/`, every choice of the `Strategy`, and all caches and seeds. A wrong result is rejected by a checker and cannot become a verified answer.

## Layers

Code is in `packages/sabrina/Sabrina/`, and the theorems about it are in the file of the same name under `packages/sabrina/Proofs/`. A theorem stays with the code only when a definition needs it.

| Layer | Folder | Contents |
|---|---|---|
| 0 | `Observability/` | Tracing. Imports nothing |
| 1 | `Semantics/` | **The specification** |
| 1 | `Logics/` | Proved theory of smaller logics, role hierarchies and property chains |
| 1 | `Frontend/` | `IO/`: readers and writers. `Preprocess/`: normalization, absorption, modules, proved to preserve meaning |
| 2 | `Calculi/` | Proved calculi: saturation, parallel EL, Horn-SHIQ, and the complete SROIQ(D) tableau with its datatype solvers |
| 3 | `Kernel/` | **The proved checkers** |
| 4 | `Engines/` | **Untrusted search:** `Coupled/`, `Hypertableau/`, `Saturation/` |
| 5 | `Procedures/` | Run an engine, check its result, state the theorem |
| 6 | `Strategy/` | Which engines run, and the end-to-end pipeline |
| 7 | `Services/` | Realization, materialization, rules, explanations |
| 8 | `CLI/` | Command line and sessions |

`packages/sabrina/tests/` holds the unit tests and `packages/sabrina/examples/` worked examples. `Verification.lean` imports everything, so `lake build` checks every proof.

### Import rules

`scripts/check_layers.py` enforces them:

1. A module imports only its own layer or lower ones. So the Kernel cannot depend on an engine.
2. `Proofs.X` counts as the layer of `Sabrina.X`, and `Proofs.lean` imports every proof module.
3. Code imports a proof module only if it is listed in `PROOF_CARRYING`.
4. Nothing in `Sabrina` imports the examples or the tests.

`scripts/check_trust.py` goes further: it follows every main theorem and every Kernel theorem to all it depends on, and fails if one rests on a theorem about an engine.

## The specification

In `packages/sabrina/Sabrina/Semantics/`:

| Concept | Lean | File |
|---|---|---|
| Ontology | `Axiom`, `Ontology := List Axiom` | `OWL2/Syntax.lean` |
| Truth, consistency, entailment | `satisfies`, `Satisfiable`, `Entails` | `OWL2/DirectSemantics.lean` |
| A correct class hierarchy | `HierarchyCorrect` | `OWL2/ClassHierarchy.lean` |
| Valid OWL 2 DL, from the W3C text alone | `SpecDL.OWL2DL`, `SpecDL.OWL2DLRegular` | `OWL2/SpecDL.lean` |
| Rules | `SatisfiableWithRules`, `EntailsWithRules` | `Rules/SWRL.lean` |
| Datatypes | `realDatatypeMap`, `datatypeMap` | `Data/Datatypes/RealDatatype.lean`, `Data/Datatypes.lean` |

`realDatatypeMap` is the official OWL 2 map, where `owl:real` contains every real number. Engines compute with `datatypeMap`, which differs only on irrational values, and proved transfer lemmas such as `satisfiable_real_iff` connect the two. Every claim SABRINA prints is about the official map.

## From a file to an answer

```
file
  │  Frontend/IO            read it                        .ofn proved, RDF/XML and Turtle trusted
  ▼
ontology and rules
  │  Frontend/Preprocess    normalize, simplify            proved
  ▼
Strategy/Pipeline           choose engines                 untrusted choice
  │  Engines, Calculi       search                         untrusted, or proved
  │  Kernel                 check the certificates         proved
  ▼
hierarchy, model, justifications
  │  CLI                    verdict and label              proved to match
  ▼
JSON or output file                                        trusted
```

### Classification

1. **Parallel EL** answers ontologies in the EL profile.
2. **Coupled classifier.** One saturation of the whole ontology settles most classes. Its state is certified, and one model of the individuals is added to it. The classes left open are searched in parallel by three engines that take turns with growing budgets: a model search, a refutation search and a hypertableau. Every model also rules out superclasses for other classes.
3. **Saturation alone, then Horn-SHIQ,** where the coupled classifier does not apply. On Horn ontologies that combine inverse properties with functional ones or cardinalities, Horn-SHIQ goes first.
4. **The proved tableau,** class by class on small modules. It is complete and always the last step.

With `--summary-only`, large ontologies that are mostly EL are split into an EL part and the rest. Large sets of individuals are first summarized into groups (`Services/ABox/ABoxAbstraction.lean`).

**With rules,** the ontology is classified twice without them. The results bound the answer from both sides, and only the pairs in between are checked with the rules (`classifyBetween`). Queries and consistency replace the rules by ground axioms, or search over data values that nobody asserted (`openDecide`).

### Certificates

| Certificate | Checker | Theorem | In `Kernel/` |
|---|---|---|---|
| Closed saturation | `certifySatClosed` | `certifySatClosed_sound` | `SaturationCompleteness/` |
| Derivation log of the saturation | `checkSatLog` | `checkSatLog_sound` | `SatCheck.lean` |
| Model of a class | `checkLocalModel` | `checkLocalModel_sound_at` | `LocalModelCheck/` |
| Refutation tree | `checkIntRefuteRoot` | `checkIntRefute_sound` | `RefutationCheck.lean` |
| Data values | `DataCertificates.check` | `check_sound` | `Data/DataCertificates.lean` |

Parallel EL and Horn-SHIQ have their own checkers next to the calculus (`checkCanonicalModel`, `checkCBCanonicalModel`).

## Main theorems

| Service | Function | Theorem |
|---|---|---|
| Consistency | `consistencyFastRuntime` | `consistencyFastRuntime_correct` |
| Classification | `classifyOntologyFastRuntime` | `classifyOntologyFastRuntime_correct` |
| Both always answer | the same two | `classifyOntologyFastRuntime_exists_correct_of_strict`, and from the W3C definition `classifyOntologyFastRuntime_exists_correct_of_spec` |
| What `--classify` prints | `ClassHierarchy.answer` | `answer_correct` |
| Realization | `realizeFromHierarchyWithModelRuntime` | `realizeFromHierarchyWithModelRuntime_correct` |
| Queries | `decideRealExtendedQuery` | `decideRealExtendedQuery_sound` |
| Materialization | `materializeRuleFreePipeline` | `materializeRuleFreePipeline_sound_complete` |
| Explanations | `explainEntailmentRuntime` | `explainEntailmentRuntime_correct` |
| Classification with rules | `classifyBetween` | `classifyBetween_correct`, `beside_of_entailsWithRules` |
| Realization and materialization with rules | `realizeLowered`, `materializeDLSafeSWRLPipeline` | `realizeLowered_correct`, `materializeDLSafeSWRL_sound_complete` |
| Rules over data values nobody asserted | `openDecide`, `openClassify` | `openDecide_sat_sound`, `openDecide_unsat_sound`, `openClassify_correct` |
| Explanations with rules | `explainRuleEntailment` | `explainRuleEntailment_correct` |
| Reading `.ofn` files | `FunctionalSyntaxFast.parseDocumentWithId` | `parseDocumentWithId_ok_iff`, `parseDocumentWithId_sound`, `parseDocumentWithId_complete_or_budget` |
| Strict OWL 2 DL checks | `checkStrictOWL2DL` | `checkStrictOWL2DL_iff` |

"Always answer" says nothing about time or memory, and from the W3C definition it has three assumptions (ROADMAP, section 2). The list `HEADLINE_THEOREMS` in `scripts/verify_axioms.py` has all of the roughly 380 main theorems.

## Strategy and profiles

A **strategy** decides how to answer and never changes the answer. The `Strategy` record (`Strategy/Config.lean`) holds the engine switches and the parameters of the search, and the theorems hold for every value. `--strategy` and `--budget` set it. When a budget runs out, the next engine continues.

A **profile** decides what the question means, so it is not part of the strategy. `--dl-profile` selects plain or strict OWL 2 DL, and `--swrl-profile` the reading of rules. Every answer names both in its `scope`.

## Observability

`Observability/Trace.lean` is the only module that prints diagnostics. `timed` and `emit` are proved to change nothing (`timed_eq`, `emit_eq`), so the traced program is the verified one. `--trace` writes one JSON line per stage to stderr, and `sabrina-dev` shows single stages ([CLI_USAGE.md](CLI_USAGE.md), Pattern 8).

## Adding an engine

1. Put it under `Engines/`. It needs no proofs.
2. Let it produce one of the certificates above, or add a new one with a checker in the Kernel and its theorem.
3. Call it from a procedure that checks the result and otherwise falls back, and add a switch to `Strategy`.
4. Add a family to `benchmarks/growth/`, and run the checks from the README and `scripts/regression_gate.py`.

Name files and definitions after the technique, not after a plan, and cite the paper in the docstring.
