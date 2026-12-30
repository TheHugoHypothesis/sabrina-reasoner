# Changelog

## Unreleased

### Changed

- **Budget-aware parallel shedding in `par2`.** `Classifiers.par2` (`Procedures/Classification/HierarchyBuild.lean`) now runs sequentially when `memoryTight` holds and wraps parallel branches in `Observability.attempt` (made reentrant-safe in `Observability/MemoryBudget.lean`), with `Observability.gaveBack` short-circuiting modular/saturation/Horn/tableau fallbacks in `ModularClassifier.lean` and `Strategy/Pipeline/Runtime.lean` when a parallel branch yields at level 2/3. On `uberon.owl` under `--memory 6G`, `classifyBetween`'s two concurrent saturations now shed one branch cleanly at 75% (dropping RSS from 4.8 GB to 2.8 GB and keeping peak RSS at 4.53 GB instead of hitting the 6 GB cap) with zero hard-coded limits and zero slowdown when RAM is available.
- **Unconditional W3C OWL 2 DL completeness theorems.** Removed all three remaining temporary hypotheses (`NoBuiltinDisjointUnion`, `NoDuplicateDatatypeDef`, and `PatternsReadable`) from `SpecDL.admitted_of_spec`, `classifyOntologyFastRuntime_exists_correct_of_spec`, `classifyOntologyFastRuntime_isSome_of_spec`, `consistencyFastRuntime_exists_correct_of_spec`, and `consistencyFastRuntime_isSome_of_spec`:
  - `Datatypes.applicableFacet` and `Datatypes.checkApplicableFacet` now validate `xsd:pattern` facets via `parseCompleteRegex` (also guarding `SWRLBuiltins.builtinToDataRange?` for `swrlb:matches` and simplifying `InvalidRestrictions.allowed`, while keeping `"its pattern is malformed"` diagnostics).
  - `Proofs/Procedures/Validation/SpecDL.lean` now proves `collectDefs_of_spec` directly from `DatatypeRestrictions` (`DefinedBySingle`) and handles `DisjointUnion` headed by `owl:Thing` / `owl:Nothing` via `normClassExpr_ok`.
  - Added `SpecDL.neg_invalid_pattern` in `Proofs/Semantics/OWL2/SpecDL.lean` and updated `ROADMAP.md` and `ARCHITECTURE.md`.

## v1.5.1 (2026-12-29)

- **No more out-of-memory crashes (`--memory <size|none>`):** SABRINA watches its own memory use and trades speed for lower RAM in stages — checkpointed search backups, dropping caches, fewer concurrent workers, and modular saturation — exiting cleanly with `UNKNOWN` if a budget still cannot be met. Normal runs stay at full speed (`+0.10%` instructions across the canary benchmarks).
- **Stronger nominal, enumeration, and `HasKey` reasoning:** long `ObjectOneOf` enumerations (`iso`, `odeClasses`), tight nominal/cardinality ontologies (`figure9`, `figure10`, `hogwarts`), and `HasKey` axioms (`lpdeskOnto`, `ssiondaily`, `nresources`) now classify directly in the coupled engine with `lean_verified: true`, cutting the wide-corpus nominals unsolved rate from **7.0% to 4.5%**.
- **Proved from the raw `.ofn` text (`text_verified`):** on self-contained `.ofn` files, `lean_verified: true` and `text_verified: true` are backed by a single `Claim.ofText` proof tying the answer directly to the raw input text.
- **Complete `--explain` over undefined datatypes and invalid restrictions:** handles counting constraints and `> 6` undefined datatypes via a verified data-reification decision procedure, and prints the original source restrictions instead of internal placeholders.
- **Cleaner RDF and datatype handling:** consumes duplicate blank-node `rdf:List` copies on `owl:Axiom` reifications (`all_constructs.owlapi.nt`: `14 → 0` unmapped triples), flags W3C §5.7 ill-formed built-in literals under `"ill_formed_literals"` with `lean_verified: false` in permissive mode, and raises the right-nested `ObjectOneOf` cutoff to `≤ 128` (`ore_ont_9540`: `57.2 s → 6.3 s`, `orridorTI2`: timeout `→ 1.9 s`).

Across all **6,936** benchmark ontologies (1,936 ORE 2015 + Modern OBO and 5,000 wide-corpus ontologies, 60 s cap, clean PGO build at `0a5bb58` prior to the `fcf4eaa` fixes):

| | v1.5.0 | v1.5.1 | Konclude 0.7.0 |
|---|---:|---:|---:|
| Solved (of 6,936) | 6,788 (97.87%) | **6,799 (98.02%)** | 6,696 (96.54%) |
| Out-of-memory kills | 15 | **0** | 23 |
| Wide-corpus nominals unsolved (711 files) | 7.0% | **4.5%** | 1.0% |
| Total wall time (6,623 jointly solved) | 2,174 s | **2,107 s** | 1,975 s |

### Added

#### Step 1 — Memory budget, staged degradation, and clean exit

- **Memory watcher and budget levels.** `Observability/MemoryBudget.lean` watches process RSS against the budget (`watchMemory`) and exposes `memoryTight` (≥ 50%), cooperative shedding (`attempt` / `outOfRoom` at ≥ 75% when running beside other workers, ≥ 90% alone), and clean exit at 100%. Logically `memoryTight` and `outOfRoom` are `false` and `attempt f x = some (f x)` by `rfl`. (`d4e348c`)
- **Halving-concurrency retries in parallel maps.** `Procedures/Classification/HierarchyBuild.lean` (`finishParts`) catches batches that gave their memory back and re-runs them beside half as many workers each round, down to one at a time, kernel-proved equal to `xs.map f` (`finishParts_eq`, `mapParallel_eq`). (`8de13d5`)
- **Cooperative search yielding.** `Engines/Coupled/SatSearch.lean`, `Engines/Coupled/UnsatProof.lean`, and `Engines/Hypertableau/Search.lean` check `Observability.outOfRoom` at their step budget checks so searches return undecided and release memory instead of growing past the cap. (`4efbe82`)
- **CLI flag `--memory <size|none>` and clean `UNKNOWN` exit.** `CLI/MemoryLimit.lean`, `CLI/Query.lean`, `CLI/SessionMain.lean`, `WorkspaceCLI/SabrinaQuery.lean`, `WorkspaceCLI/SabrinaSession.lean`, and `CLI_USAGE.md` add `--memory` (defaulting to a share of available RAM), exit cleanly from the watching thread with JSON `UNKNOWN` (`rc=2`) when the cap is reached, note when an undecided search hit the budget, and format sub-1 GB budgets in MB. (`19e566d`, `4f77e71`, `b62225b`, `1240d5a`)
- **Skip caches under memory pressure.** When `memoryTight` holds, coupled search skips class caches (`Engines/Coupled/Search.lean`) and shared-model stacking (`Procedures/Classification/CoupledClassifier.lean`). (`3ba5bf1`)
- **Layer/trust compliance and level-2 worker stability.** Kept layer-0 `MemoryBudget.lean` import-free via an `onLevel` callback from `MemoryLimit.lean`, routed session verdict checks through `Response.isUnknown`, prevented `givesBack` from aborting the last active worker at level 2, and started retry concurrency at `workers / 2`. (`86395aa`, `e121196`)

#### Step 2 — Checkpointed backtracking in deep coupled model searches

- **Periodic backups instead of a state copy per choice.** `Engines/Coupled/SatSearch.lean` (`searchWithBackups`) and `Engines/Coupled/Step/*.lean` record a compact trail of failed alternatives and replay from periodic backups when many choices are open or memory is tight, avoiding quadratic state copying. (`8a5ca33`)
- **Node-count cutoff to protect small searches.** Scaled the automatic switch to `searchWithBackups` by both choice depth and node budget (`nestedChoices := 512`, `nestedNodeBudget := 131072`) while still switching immediately on `memoryTight`, eliminating the `+17.7%` slowdown on `ore_ont_11477`. (`74449c2`)

#### Step 3 — Saturating in parts (modular coupled classification)

- **Clean global saturation abort.** `satLoopGo` in `Engines/Saturation/Graph.lean` checks `fuel &&& 15 == 0 && Observability.outOfRoom fuel`, returning `saturated := false` and dropping its derivation log (`log := #[]`); `classifyCoupledProblem` returns `none` when saturation did not complete, releasing the global graph. (`48b84a6`)
- **Kernel-verified modular coupled classifier.** Added `Procedures/Classification/ModularClassifier.lean` and `Proofs/Procedures/Classification/ModularClassifier.lean` (`classifyCoupledModular`, `classifyCoupledModular_sound`), partitioning named classes into batches, extracting ⊥-locality modules (`extractBotModuleWithIndex`), classifying each module with `classifyCoupled` (halving batches on `none`), and combining certified answers via `ValidBotModule.sat_iff`, `entails_iff_of_signature`, and `not_entails_sub_of_absent`. (`cc2f6c2`)
- **Pipeline wiring and live-RSS re-checking.** Added `classifyCoupledOrModular` (`classifyCoupledOrModular_sound`, `classifyCoupledOrModular_workers_eq`) in `Strategy/Pipeline/Runtime.lean` so whole-ontology saturation failure falls back to modular saturation before tableau fallback; `givesBack` re-checks live RSS at level 3 so a new stage does not abort on a stale level after memory is freed. (`94f4f5d`)
- **Tight-memory refinements for modular and coupled classification.**
  - Stop modular batching early when a non-empty minimal empty-signature module fails so unsolvable global cores fall through promptly to tableau fallback, and release saturation graphs instead of `leaveAllocated` when `memoryTight` holds. (`3306188`, `3b4c863`)
  - Disable parallel `overlapCheck` (concurrent log replay), `par2IfSeq` (concurrent context certification and shared models), and custom-datatype `par2` overlap in `CoupledClassifier.lean` when `memoryTight` holds so peak RAM is not doubled. (`9bb0094`)

#### Nominals, enumerations, and `HasKey` in the coupled classifier

- **Balanced disjunction trees for long `ObjectOneOf` enumerations.** `Concept.oneOf` in `Semantics/SROIQD/Semantics.lean` builds a bottom-up balanced disjunction tree (`Concept.disjBalancedAux`, height ⌈log₂ N⌉) when an enumeration has more than 8 individuals, while keeping short enumerations (≤ 8) right-nested (`Concept.oneOfRight`) to preserve 1-step atomic branching; updated `oneOf_holds_iff` (`Frontend/Preprocess/Normalize.lean`) and `Concept.oneOf_ok` (`Proofs/Procedures/Validation/SpecDL.lean`). Cuts `iso.owl` from >5 GiB OOM / 35.6 s fallback to **0.58 s / 130 MiB** and `odeClasses.owl` to **0.15 s / 88 MiB** directly in `pipeline.coupled`. (`76d60e0`, `ae1ae9c`)
- **Relaxed `certNominals` and `LocalModelCheck` `nomCoLe` to match the soundness proof.** Updated `SatClosed.nomCoLe`, `certNominals`, `certNominals_sound`, `Cardinality.lean`, `LocalModelCheck/Checker.lean`, and `LocalModelCheck/Soundness.lean` so nominal `.max m s d` closure ignores inactive incoming sources, accepts incoming edges whose source carries `¬d` (even when non-nominal), checks the canonical node `nomCanon(v)` instead of requiring `v = nomCanon(v)`, accepts matching self-loops on `nomCanon(v)`, and skips the `rCanon?` scan when `!hasNomV || inc.isEmpty`. Also added incoming-edge diagnostics to `sabrina-dev critabox`. Solves `figure10.owl` (**0.19 s**), `hogwarts.owl` (**0.25 s**), and `figure9.owl` (**18.97 s**), all with `lean_verified: true`. (`8352498`, `ae1ae9c`)
- **Kernel-certified `HasKey` support in the coupled classifier.** Replaced `CoreProblem.noKeys` with `keysCore` (`CertifyCore.lean`), promoted `nodeDataSol` to a computable definition in `Spec.lean`, added `SatClosed.keysClosed`, `certKeys` / `certKeys_sound` (`CertifyLabels.lean`, `CertifySatClosed.lean`), and `checkLocalKeys` (`LocalModelCheck/Checker.lean`, `Soundness.lean`) with O(1) fast paths when `p.keys.isEmpty`, proved `p.Models.keys` in `ModelTheorem.lean` via injectivity of `objProj` on named objects of `unravelInterp`, and seeded `k.cls`/`k.cls.dual` into `coupledCoreSeeds`. Solves 10/10 dev-half `HasKey` ontologies with `lean_verified: true` (9/10 directly in `pipeline.coupled`), including `lpdeskOnto.owl` (**0.05 s**, previously >20 s timeout), `ssiondaily.rdf` (**0.36 s**), and `nresources.rdf` (**0.35 s**). (`1d423c8`)

#### `--explain` over undefined datatypes and invalid restrictions

- **Original invalid-restriction axioms in `--explain` output.** Threaded source-axiom mapping through `InvalidRestrictions.lean`, `OFNQuery.lean`, and `SessionMain.lean` so justifications involving invalid OWL 2 datatype restrictions print the original `DatatypeRestriction` axioms instead of internal `urn:sabrina:unknown-restriction:…` placeholders, in both one-shot `--explain` and session `explain`. (`cc8ba84`)
- **Verified data-reification decision procedure for undefined datatypes.** Added `Services/Explain/FreeDataDecision.lean` and `Proofs/Services/Explain/FreeDataDecision.lean` (`decideWithFreeDatatypes?`, `decideWithFreeDatatypes_iff`), reifying the data domain into disjoint object/data sorts with concrete literal nominals, pruned wider-data partition cells, infinite cell witnesses, and iterative bounded-cell promotion. Wired `decideWithFreeDatatypes?` and pairwise-disjoint `disjointSlices` into `Services/Explain/FreeDatatypes.lean` (`freeSolve_exact`), deciding data cardinality constraints (`DataMin`/`DataMax`/`DataExact`/`FunctionalDataProperty`) and `> 6` undefined datatypes with strictly standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`). (`91031b0`)

#### Text-level verification for `.ofn` documents

- **`Claim.ofText` and `text_verified` tied to `FunctionalSyntaxSpec.Reads`.** Extended `CLI/Claim.lean` with `ReadsText`, `Claim.ofText`, and `text_verified` (guarded alongside `verdict` and `lean_verified` by `scripts/check_trust.py`), proved `readsText_of_parseDocumentWithId` (via `FunctionalSyntaxFast.parseDocumentWithId_sound`), `dropSQWRLQueries_eq_of_zero`, `readDocumentWithOriginals_eq_of_empty`, and `prepareSWRLProfile_eq` in `Proofs/CLI/Routes.lean`, added single-parse `parseClosureWithTextProof` in `CLI/Decide.lean`, and threaded `Proved (ReadsText …)` through `CLI/OFNQuery.lean` and `CLI/SessionMain.lean` across all commands. Covered by `SabrinaTests/TextClaimTests.lean` and updated `ARCHITECTURE.md`, `CLI_USAGE.md`, and `ROADMAP.md`. (`37e4ab6`)

#### RDF reification, ill-formed literals, and medium enumerations

- **Orphan blank-node subgraphs on `owl:Axiom` / `owl:Annotation` reifications.** `OWLMapping.lean` and `StreamingXML/ResidualAndAPI.lean` now record blank nodes referenced by `owl:annotatedSource` / `owl:annotatedTarget` and consume any remaining orphan subgraphs (such as duplicate `rdf:List` copies emitted by OWL API for annotated `DisjointUnion`, `ObjectPropertyChain`, and `HasKey`) in a post-pass after axiom mapping (`all_constructs.owlapi.nt`: `14 → 0` unmapped triples, `lean_verified: true`), while leaving non-OWL RDF lists unmapped. (`fcf4eaa`)
- **Ill-formed built-in OWL 2 literals in permissive mode.** `CLI/SWRLProfiles.lean` and `CLI/SessionMain.lean` now detect built-in OWL 2 literals outside their lexical space (W3C §5.7, e.g. `"300"^^xsd:byte`, `"c"^^xsd:byte`) in logical axioms and SWRL rules, report them under `"ill_formed_literals"`, and withdraw `lean_verified: false` / `text_verified: false` across both one-shot CLI and session server (`--strict-owl2dl` continues to reject them as `UNSUPPORTED`). (`fcf4eaa`)
- **Raised right-nested `Concept.oneOf` cutoff (`≤ 8 → ≤ 128`).** Keeps medium enumerations right-nested in `Semantics/SROIQD/Semantics.lean` to preserve 1-step atomic branching (`ore_ont_9540`: `57.2 s → 6.3 s`, `orridorTI2`: `60 s` timeout `→ 1.9 s`) while large enumerations (`iso`, `odeClasses`) still build balanced disjunction trees (`0.5 s`). (`fcf4eaa`)

## v1.5.0 (2026-12-28)

- **About twice as fast, with half the memory,** and 11 more benchmark ontologies solved.
- **Proved to always answer:** classification and consistency reach a correct answer on every rule-free ontology that passes the strict OWL 2 DL checks, given enough time and memory.
- **Proved reading of `.ofn` files:** the parser follows a written-down W3C grammar. Files that break it are now refused.
- **Large ontologies with SWRL rules** can be classified.
- **Fewer refused files:** datatype restrictions that OWL 2 does not allow now give a warning, and the rest of the ontology is still answered.

On the 1,936 benchmark ontologies (60 s, 16 workers):

| | v1.4.13 | v1.5.0 |
|---|---|---|
| Solved | 1,895 | **1,906** (none lost) |
| Time for the 1,895 that both solve | 2,582 s | **1,311 s** |
| Sum of their peak memory | 704 GiB | **374 GiB** |
| Highest peak memory | 20.3 GiB | **4.1 GiB** |

On 5,000 further ontologies from outside ORE, collected to see whether SABRINA is tuned to one benchmark, it solves 4,882 (Konclude 0.7.0: 4,782).

### Benchmark

Largest gains among the ontologies that both versions solve:

| | v1.4.13 | v1.5.0 |
|---|---|---|
| `ore_ont_5753` | 58.5 s | **2.7 s** |
| `ore_ont_1886` | 53.5 s | **1.1 s** |
| `ore_ont_4049` | 45.1 s | **1.5 s** |
| `ore_ont_16853` | 39.9 s | **0.3 s** |
| `ore_ont_9540` | 36.2 s | **5.1 s** |
| `ore_ont_9577` | 35.9 s | **7.3 s** |

- Newly solved are `ore_ont_20`, `1270`, `2738`, `2874`, `10568`, `10926`, `10949`, `15074`, `15687`, `15846` and `16286`.
- A few ontologies take longer, the most `ore_ont_16008` (3.8 s to 7.5 s) and `ore_ont_12898` (9.9 s to 12.7 s).
- The times were measured at `2e3eff0`; later changes made the same answers cheaper still.

### Added

- **Reading `.ofn` files is proved.** `FunctionalSyntaxSpec.lean` writes down the W3C grammar of the functional syntax independently of the parsers: `Denotes` is the strict W3C text, `Reads` adds five named extensions (E1 to E5) that real files need. A text has at most one meaning (`Reads_unique`). The reference parser accepts exactly what `Reads` describes (`parseDocumentUnbounded_iff`), and the fast parser that the program uses gives the same result as the reference parser for every text and every number of workers (`FunctionalSyntaxFast.parseDocumentWithId_ok_iff`). The one exception is the limit against expansion attacks (`iriExpansionBudget`), where a document is refused. Both parsers are now total. RDF/XML and Turtle stay tested, not proved. (`74b9d06`, `0ad606b`, `14bcad6`, `32c4f40`, `2198040`, `2dfd698`, `b1b4118`, `7216aa0`, `77874fb`, `5d8fb6f`, `57b74de`, `1d90b68`, `97b9095`, `64379df`, `bd51623`, `08e05b3`)
- **Classification and consistency always answer.** For every rule-free ontology that passes the strict OWL 2 DL checks, `--classify` and the consistency check return an exact answer, whatever the strategy or number of workers (`classifyOntologyFastRuntime_exists_correct_of_strict`, `consistencyFastRuntime_exists_correct_of_strict`). This says nothing about time or memory. (`7f384f5`, `0146c6f`, `23c95d7`, `d708cbc`, `9427fd1`, `93baaf7`)
- **OWL 2 DL defined from the W3C text.** `Semantics/OWL2/SpecDL.lean` states which ontologies are valid without using any of SABRINA's own checks, with a proved example for each rule and each boundary. The theorem above also holds from this definition, under three assumptions that the ROADMAP lists (`classifyOntologyFastRuntime_exists_correct_of_spec`). (`871e6b0`, `20e608e`, `ef0582a`, `78c9143`, `560bb31`, `1011e42`, `1692058`)
- **Classification with SWRL rules on large ontologies.** Rules that are consistent with the ontology add no subsumption between named classes beyond the part of the ontology that individuals cannot reach (`beside_of_entailsWithRules`). `classifyBetween` therefore classifies twice without rules and checks only the pairs in between, instead of looking for one model per pair. It also works where rules read data values nobody asserted and where a datatype is not in OWL 2. (`9631719`, `81dc78d`, `2e3eff0`, `568a86b`, `d4b5268`, `cd5572a`, `cb92d6c`)
- **Datatype restrictions that OWL 2 does not allow.** A malformed `xsd:pattern`, a facet the datatype does not take, or a facet on a datatype outside OWL 2 made the whole document `UNSUPPORTED`. Such a restriction is now read as an unknown part of its datatype, with a warning and `lean_verified: false` (`Frontend/Preprocess/InvalidRestrictions.lean`). What is entailed under this reading holds whatever the restriction means (`entails_of_read`). The strict mode still refuses these documents. (`4599b91`)
- **More ontologies with datatypes outside OWL 2.** Two classifications bound the answer, and where they differ, further readings of the unknown datatypes are pooled (`poolReadings`). Models that give a property with such a range no value are accepted. (`2455db6`, `042bb59`, `89f8e84`)
- **`owl:real` in `--classify`:** the saturation and coupled classifiers now take it. (`76ca2ad`)

### Changed

#### Engines that take turns

v1.4.13 introduced the turns: the engines that decide a class rotate with growing amounts of work (`takeTurns`), instead of running in a fixed order. These changes decide who gets how much, and when:

- The refutation search doubles its node limit in every turn. (`bcd8d59`)
- The model search pays for the labels it adds, not only for its steps. (`0d0d410`)
- The model search that does not reuse nodes runs one turn behind the one that does. (`c040f5b`)
- Other models of the individuals are tried before a turn that costs more than building one. (`17d8b44`)
- The classes still open share the price of a new model of the individuals. (`facfe04`)
- The hypertableau joins in on ontologies of any size. It gets a full share after a clash, and otherwise first has to earn its own translation (`Hypertableau.turnWork`). (`6de255a`)
- The first quick look for an inconsistency grows with the ontology. (`5cc8a68`)

#### Hypertableau

The engine itself came with v1.4.13.

- **No size limit.** It was removed (`8a8910e`), came back because `ore_ont_15687`, `5260` and `7712` got 11 to 15% slower (`0907ca8`), and was then replaced by the rule for turns above (`6de255a`).
- When the Kernel rejects a model, the search goes back to the choices that gave an individual foreign labels. (`6838571`)
- It can build a model of the individuals made for one class, when the shared one does not suit it. (`b1889ec`)
- Edges that follow from a transitive property are left out of its models, so repeated nodes are found and the model can end. (`9a56d4f`)
- A parent counts towards the "at least" bounds of its child. (`c1fd0c6`)
- It asks only the data questions that the checker asks. (`8572e50`)

#### Coupled search

- Large models are searched in place, with a backup every few steps instead of a copy at every choice. (`617d948`)
- The edges into a node are kept in chunks, so adding one no longer copies them all. (`750b3e7`)
- Loops over chunked arrays are compiled together with their body. (`175e7e2`)
- Axioms with several conditions are found by the labels of a node, instead of reading all of them. (`d3ed1b0`, `811bbd3`)
- The Kernel merges two nodes of a refutation by changing only what mentions the dropped one. (`b67d22f`)

#### Models of the individuals

- When the first model does not suit a class, others are tried for every open class, in parallel. (`914903f`)
- New models are built for the most specific open classes, not for the first eight. (`6821375`)
- The search for the first model runs beside its seeds instead of after them. (`1cca26b`)

#### Models shared between classes

With individuals, the Kernel nearly always rejected these models. `ore_ont_9151` now takes 5 s instead of 23 s.

- Every individual has one node, and an individual that is replaced is copied for whoever still uses it. (`41ccb10`)
- The old nodes of replaced individuals are left out. (`9f9499d`)
- A helper node counts its predecessor as a neighbour. (`d985895`)
- Two edges to the same individual count as one neighbour, whichever of its nodes they go to. (`9a34b74`)
- The Kernel check accepts that individuals with an "at most" restriction have each other as neighbours. (`fa6a50f`)

#### Saturation and its check

- The Kernel checks edges with a list per node instead of one large hash set. (`8f375f8`)
- The checks are cut into small pieces, and each loop is compiled with its check. (`045db85`)
- All of them use the same parallel range check. (`c63b372`)
- The derivation log is replayed while the graph is being checked. (`9cb57ec`)
- A neighbour that already has everything an edge gives is reused. (`3368515`)
- Property hierarchies are closed without visiting properties that join nothing. (`fda622b`)

#### Preparing the ontology

- **Unused properties:** domains, ranges and chains of properties that no class axiom or assertion can use are dropped, with a proof (`PropertyModule.lean`). This solved `ore_ont_1270` and `ore_ont_16286`, which needed more than 20 GB. (`2b36ce9`, `7bb2ee3`)
  - The other axioms keep their order. (`2072f38`)
  - The same happens before saturation is asked for a contradiction. (`3543d4a`)
- **Property ranges:**
  - A range is attached only to nodes that have the property; this solved `ore_ont_15687`. (`53ff62b`)
  - It then moved to the target of each edge, instead of labelling every node with the rule. (`0958d56`)
  - Exceptions on the way there: properties between individuals (`e9ad824`), properties under a universal on the left (`19009cb`), and ontologies too small to gain from it (`ed8d4e6`).
- **Unions on the left:**
  - They are split only under a class name. (`6b2e828`)
  - Short ones stay whole if an axiom has them on the right. (`3f099eb`)
  - Long ones are flattened in linear time; this solved `ore_ont_10949`. (`f4687fb`)
- Each distinct existential on the left gets one name. (`c1fad2c`)
- Class expressions that hold everywhere, such as "at least 0", are simplified. (`5642628`)
- Property axioms that always hold, such as a transitive `owl:topObjectProperty`, are dropped. (`54db417`)

#### Data values

- Duplicate numeric samples are removed in linear time; this solved `ore_ont_20`. (`8291eaf`)
- Only the group of data properties that got a new label is solved again. (`d083989`)
- Answers about sets of data labels are kept. (`b6c673c`)
- Data ranges are checked before a label is taken. (`7b2c21a`)
- More values than an upper bound allows are refused without a search. (`63ce3ed`)
- Data edges are indexed when they are closed under super-properties. (`d71a355`)
- The table of data super-properties is built from one index (`4124394`), and properties without any are answered at once (`12eb434`).

#### Small ontologies with individuals

These changes are in the quick model finder, which proposes one model of the whole ontology.

- A class limited to a list of individuals uses a listed one as its witness. (`3c83be0`)
- Axioms are checked only near nodes that changed. (`ae4a7b5`)
- It merges individuals that must be the same, and neighbours that an "at most" restriction joins. (`dfd421e`)

#### SWRL rules

- The individuals of an ontology with rules are collected in linear time. (`81dc78d`)
- Open pairs that exclude each other are asked by halves, saturation first. (`cb92d6c`)
- Rules over data values nobody asserted: instances whose body is asserted fire before the search tries values. (`ab91a3b`)

#### Reading `.ofn` files

- **Files that break the grammar are refused.** These used to be read, some of them with a wrong meaning: escapes other than `\"` and `\\` in a string, characters that XML forbids, a missing space between two names or before a string, language tags that are not well formed (`@en_US`, `@ en`), too few arguments (`ObjectUnionOf` with one class, an empty `ObjectOneOf`), relative IRIs, and the empty label `_:`. No benchmark ontology is affected. (`14bcad6`, `32c4f40`)
- Reading takes 5 to 9% fewer instructions, through byte tables. (`0faf5e2`)

#### Memory, builds, tests and documents

- The large graph and the tables of the search are left to the end of the process, instead of being freed piece by piece before the answer. (`aa79038`, `221f8bf`)
- New PGO profile for the release binaries: 4 to 5% fewer instructions on most ontologies it was not trained on. (`9f560dc`)
- Release page with one archive per system, a download table, and a text written from this file (`scripts/release_notes.py`). The single programs keep their names. (`d965b67`)
- The rule tests are 14 files that run side by side: 45 s instead of about 200 s. (`0e74ca3`)
- The growth tests no longer take a change of engine for growth. (`cdf8c6f`)
- The generator of the round-trip tests writes only valid documents. (`b65c39d`)
- README and ARCHITECTURE are rewritten, shorter and up to date (`6786e56`, `5be6ea0`), and the ROADMAP lists only open gaps and future work (`627bf5f`, `6df02e1`).
- This changelog. (`2a8bf0b`, `9d88adf`)

### Fixed

- **Valid large `.ofn` files refused as an attack.** The parallel reader counted a name again in every part of the file that uses it, so a document could pass with one worker and be refused with four. (`7a2b4ac`)
- **Comments in `.ofn` files:** a `#` directly after a prefixed name starts a comment, and a carriage return ends one. (`32c4f40`)
- **`DisjointUnion` of `owl:Thing` or `owl:Nothing`** is read as OWL 2 defines it; these ontologies were `UNSUPPORTED`. (`a1a7e61`)
- **A datatype definition written twice** counts once, because an ontology is a set of axioms; these ontologies were `UNSUPPORTED`. (`f65ddff`)

### Tried and taken back

- **Enumerations on the left of an inclusion, split into one assertion per member** (`e5cf985`, taken back in `6e12440`). It solved two ontologies with very long lists and lost `ore_ont_3080` and one other. The ROADMAP has the idea that should keep all four.

## v1.4.13 (2026-12-24)

### Added

- **Growth tests (`benchmarks/growth/`):** 29 families of generated ontologies, for every engine, run at a size and at a quarter of it. The test fails when CPU time, memory or a stage grows faster than expected, or when many workers are slower than one. It takes about a minute, needs no corpus, and runs in CI. Two families that grow faster than linearly today are marked with the reason.
- **`--explain` with datatype definitions:** every answer that depends on a `DatatypeDefinition` was `UNSUPPORTED` (`UNKNOWN` where rules read data values nobody asserted), because the search for minimal sets also asks what follows without the definition. `freeSolve` (`Services/Explain/FreeDatatypes.lean`) decides that: a model with some definition is a model without one, and an ontology that is inconsistent in every case for the datatype is inconsistent (`freeSolve_exact`). Explanations with and without rules use it and are proved as before, complete lists included. What stays open is in the ROADMAP.
- **`owl:real` and datatype definitions next to SWRL rules:** answers were correct but unverified, or `UNKNOWN` when a rule reads data values nobody asserted. Where the grounding of the rules is exact, consistency, queries and `--classify` are now proved for every ontology, `owl:real`, datatype definitions and `owl:topDataProperty` included: a rule without data variables and built-ins is a condition on finitely many ground axioms (`satisfiesDLSafeRule_iff_groundAxiom`), and the transfer between the datatype maps keeps those (`satisfiableWithRules_real_iff_ground`). Where rules read data values nobody asserted, datatype definitions are unfolded in the ontology and the rules before the case search (`ruledForm`, proved by `unfoldRuled_sat_iff`), for consistency, queries, `--classify`, realization, `--materialize` and its sub-data-property check; some such inputs did not finish before. `owl:real` values nobody asserted that a rule reads stay `UNKNOWN`.
- **Arithmetic and order on data values nobody asserted:** with an age of at least 18 and `size = age + 1`, "size at least 19" is now entailed with a proof; before, the answer was `UNKNOWN` or unverified. `symDecide` (`Services/Rules/SWRLReduction/SymSearch.lean`) names such values and splits on what holds of them. `DataTheory.lean` and `LinearArith.lean` refute a case for all values at once: linear arithmetic with integer rounding, bounds on products, `abs`, `floor`, `ceiling`, and the order of numbers and strings (`theory_sound`). `openDecide` (now in `OpenDecide.lean`) uses it, so classification, realization, materialization, queries and `--explain` do too. Sub-data-property pairs under rules that compare or compute with two variables are decided the same way. Rules that keep generating values stay undecided.
- **All property assertions on every proved `--materialize` route:** the runtime fallback, the case search and the certified route wrote entailed object and data property assertions but reported `assertions_complete: false`. `Services/ABox/AssertionFill.lean` now takes one verified model of the document, decides the assertions that hold in it and are not written, all in one consistency check when none is entailed, and adds the entailed ones, including values no literal of the document names. `complete_correct` proves that none is missing when the response says `assertions_complete: true`, with and without SWRL rules.
- **Exact answers when rules read data values nobody asserted:** an age that must exist but is not given left consistency undecided (`UNKNOWN`) or subsumptions and types unproved (`lean_verified: false`). `openSearch` (`Services/Rules/SWRLReduction/OpenSearch.lean`) splits each violated rule instance into cases, and range lemmas (`OpenLemmas.lean`) refute whole ranges of values instead of one value at a time. `Services/ABox/OpenServices.lean` classifies, realizes and materializes with it (`openClassify_correct`, `openRealize_correct`, `openMaterialize_correct`). Consistency, queries, `--explain` and sub-data-property checks try it first.
- **`--explain` proves its list is complete:** answers carry `justifications_complete`, and `--max-justifications all` (`"max_justifications": "all"`) lists every minimal justification without a limit. `explainInconsistencyRuntime_correct` and `explainEntailmentRuntime_correct` prove that a complete list misses none; `explainRuleInconsistency_correct` and `explainRuleEntailment_correct` prove the same with SWRL rules.
- **Hypertableau engine (`Engines/Hypertableau/`; `fe8627c`, `90c48aa`, `e2cba0c`):** a second search for the classes the coupled search leaves open. It works on DL-clauses with anywhere blocking and backjumping over the choices a clash depends on, covers datatypes, and reuses nodes of the saturation instead of building witnesses again. It is untrusted: the Kernel checks its models and refutations with the checkers that were already there. `ore_ont_934` takes 0.25 s instead of more than 60 s.
- **Reuse between classes in the coupled classifier (`f28e0d3`, `6c86cb9`; `KnownPossible.lean`, `PseudoMerge.lean`):** every model found rules out superclasses for all classes in it, two solved models are merged without search where they fit, and subclasses reuse the refutations of their superclasses. All of it is checked by the Kernel.
- **Horn-SHIQ with inverses and functional roles (`8c33676`):** a finite model does not always exist there, so the engine now builds one that is unravelled into a tree, and derives what a witness implies for its parent. `UnravelModel.lean` proves the answers exact. The engine used to leave these ontologies to the others.
- **Nominal absorption (`c349fa9`, `NominalAbsorption.lean`):** axioms whose left side holds a nominal or a value become assertions about it. Proved, and off by default (`Strategy.useNominalAbsorption`).
- **Verified `P-ABS2` binary absorption preprocessor (`9488404`, `91b0bf4`):** added `Frontend/Preprocess/BinaryAbsorption.lean` wired into `CoupledClassifier.lean` behind `Strategy.useBinaryAbsorption` (default `false`; `Coupled` already indexes binary `.conj` natively).
- **`--update-baselines` mode for `scripts/regression_gate.py` (`e8c8324`):** refreshes canary baselines and updates `scripts/regression_baselines.json`.
- **`--count-only` option for `sabrina-dev parse` (`2f1cd4b`):** runs the full parse + `OWLMapping` pipeline and prints counts instead of rendering/deduplicating/sorting every axiom string.

### Changed

- **Small ontologies that did not finish:** `ore_ont_778`, `4903`, `11647` and `4796` now take 0.4 to 5 s instead of more than 28 s or never, with the classification of Konclude. `ore_ont_3080` takes 25 s and did not finish in 60 s.
  - Data values: ranges that allow no common value are left out before values are sampled. Overlapping intervals have linearly many combinations that are not empty, and all of them, exponentially many, were visited. The pool of values is proved to stay the same (`partitionSamples_eq_fast`). The search for the values compiles the ranges once, and is proved to give the same result (`solveLowersCompiled_eq`).
  - Hypertableau: refutations are kept as trees and conflicts jump back by their dependencies alone; nodes are expanded and checked for blocking one at a time; the search is limited by its work instead of a number of nodes, so large models are found; universals over role chains travel through the graph, so blocking and delegation keep them.
  - Coupled search: a witness merged into the parent is counted once; the shared models merge a witness first with one that already meets its filler.
  - The certificate check accepts predecessor witnesses for whole groups of a cardinality (`predSomeB_sound`).
  - The engines that decide a class take turns (`takeTurns`), with four times the work in every turn, and other base models of the ABox take turns as well (`coupledTakeBaseTurns`). Before, they ran in a fixed order with fixed limits, and no limit suited every ontology. The refutation search counts its work, not its steps, so `--budget unsat=` and `abox-refute=` are now amounts of work.
- **`--classify` no longer lists pairs for unsatisfiable classes:** `subsumptions` in the full output, and in the session's `classify`, now holds only pairs with a satisfiable subclass, the ones `subsumption_count` counts. An unsatisfiable class is below every class, so `ore_ont_10621`, with 33,433 of them, had about 1.4 billion pairs and ran out of memory. Read the unsatisfiable classes from `unsatisfiable`. The new list is part of the proved answer (`AnswerExact.satSub`).
- **`--materialize` writes one axiom for an unsatisfiable class:** `SubClassOf(C owl:Nothing)`, from which every other superclass of `C` follows. It also wrote `C` below every lowest satisfiable class, or below every class with `--all-inferred`, and with 500 unsatisfiable classes it did not finish in 40 s. The completeness theorems are unchanged.
- **Proofs apart from code:** theorems moved from `packages/sabrina/Sabrina/` to `packages/sabrina/Proofs/`, same folders and same names, so the code is about half its former size (122,000 lines instead of 250,000). The new library `Proofs` is part of the default build, and `scripts/check_layers.py` lists the modules whose definitions need theorems and may import them.
- **Engine functions split:** the longest functions of the engines are now a state, one function per rule or step, and a short driver, with the same answers:
  - the search step of the coupled classifier (`Engines/Coupled/Step/`), its shared model builder (`Engines/Coupled/Shared/`) and its refutation search (`Engines/Coupled/Refute/`, where rules choose a move and one function carries it out);
  - the status pass of the saturation graph (`Engines/Saturation/Status/`);
  - Horn saturation (`Calculi/Saturation/Horn/Worklist/`, also about 27% faster), and the Horn model builder with its role edges (`Horn/Canonical/RoleEdges.lean`);
  - the quick model search of the tableau (`Calculi/Tableau/SROIQD/Search/CanonicalModel/`).
- **Duplicated helpers merged:** code that was pasted between files now lives in shared modules, and traced and untraced runs use the same coupled classifier.
- **`lean_verified: true` needs a proof to compile:** a verdict and its label are printed from one `Claim`, and the label is `true` only with a proof of `Claim.Holds`: what that verdict says about the parsed document, under the official semantics (`CLI/Claim.lean`). Before, the commands passed a Boolean. `CLI/Routes.lean` and `CLI/LiveRoutes.lean` apply the soundness theorem of each engine to its result; `scripts/check_trust.py` rejects other CLI code that writes `verdict` or `lean_verified`. `real_semantics_certified` is now `true` exactly on proved answers.
- **Live EL answers in `sabrina-session`:** `ENTAILED` carries `"consistency_checked": false` until the active ontology is known to be consistent. The `--saturation-report` diagnostics call their own certificate check `saturation_certified` instead of `lean_verified`.
- **Faster parallel EL (`7945bab` to `30c3cd7`, `d03c3ef`, `2a885e8`):** the check of the canonical model finds existential axioms through an index of frequent fillers (12 to 22 times faster on the slowest group of ontologies), saturation shares less between workers (20 to 30% less time), and collecting the classes, normalizing and extracting the taxonomy run in parallel.
- **Faster parsing (`95bda11`, `33f9233`, `62b7566`):** large RDF/XML documents are read by several workers (`chebi-lite` 2.8 times faster, `go-basic` 2.1 times) and skip annotations that are not kept. The functional-syntax reader finds repeated names without comparing whole strings (12% less time).
- **Faster lazy rule loop (`0e84c6d`):** the models of a round are checked against the rules in parallel and through an index. `ore_ont_8250` takes 0.65 s and did not finish before.
- **Less repeated work in the coupled classifier (`fe4cfd7`, `502c584`, `cc3f045`):** the search and the certificate check share their tables, and nominals are checked only where there are some.
- **New PGO profile (`9a026fa`)** for the release binaries, after the EL and parser changes.
- **Incremental critical-ABox setup and live `SatState` warm-starting (`ee7143e`, `d06d349`):**
  - `buildCritABoxModel` now extends `ban`, `critNomRoot`, and `sDist` incrementally when `roots` grows (only BFS-ing and allocating newly added roots, reusing `sDist` with RC=1 when no edge hits a newly banned `.satNode`), drops the duplicate unpropagated `s` copy during seeding, and tracks `rootLocal` for exact `nomOverrides` fallbacks.
  - `seedCritNomEdges` now passes `runChainPass := false` to `propagate` (matching `searchSatStep`, which flushes chains before returning `.sat`), and skips empty-`inn` nodes in the inverse `.max` loop.
  - Added `SatRawRes` / `SatStepRes.satCrit` / `SatCritRes` and `searchSatAuxRaw` / `searchSatAuxCrit` so intermediate critical-ABox rounds keep the live `SatState` without converting through `LocalGraph` / `dedupNomEdges`, warm-starting round 2+ directly from the previous round's completed state (falling back safely to incremental `sDist` if any edge hits `newBan`, clashes, or hits `incomplete`).
  - `ore_ont_8480`: round 2 `init_s` + `seed_dist` + `round` dropped from ~1,880 ms (after `ee7143e`) to **14 ms** (`warm_s` 0 ms, `warm_round` 14 ms), total **11.57 s** (was 16.88 s); `ore_ont_16315`: 50.37 s → **32.49 s**; `ore_ont_3087`: `seed_dist` > 11.5 s → 5.58 s and 60 s peak RSS 21,445 MiB → **5,740 MiB**; `ore_ont_7557`: 60 s peak RSS 24,669 MiB → **5,268 MiB**. Full benchmark (`2026-12-20-ee7143e-full-1937`, non-PGO default build, 63 known timeouts carried over): **1,869/1,936 decided** (**1,856/1,920 ORE = 96.67%**, 1,854 Lean-verified), summed wall time **2,866.7 s → 2,724.7 s (−5.0%)**, SABRINA faster than Konclude on **603/1,863** (up from 560; geomean 0.72× → **0.77×**). All 54 `subsumption_count` differences match `unsatisfiable_count * class_count` from `0250c18`.

### Removed

- **Unused code:** definitions and lemmas that nothing referred to, and the countermodels for nearly Horn ontologies (`runHornCBWithPartialModel`, `checkCBPartialModel`, `checkCBDisjointPartialModel` with their proofs), which no command had used since the coupled classifier replaced them (`d8926ee`).

### Fixed

- **Custom datatypes and `owl:real` ranges (`0a04824`):** the stronger version of an ontology with custom datatypes could give a literal a value outside the declared range of its property, so the two versions disagreed and the class was left open. It now picks a value inside the range, and `owl:real` restrictions on a property with an integer range are read as integer ranges (`tightenOwlRealRanges_models_iff`).
- **Costs that exploded with size**, found by the growth tests; answers are the same:
  - *Tableau modules:* finding the module of a class went over the whole ontology. `LocalityIndex` now lists each axiom under few symbols and is checked once to miss none, so a module costs its own size. 2,000 independent modules take 0.1 s instead of 1.4 s.
  - *Unsatisfiable classes:* `ClassHierarchy` keeps them apart instead of listing each below every class. 8,000 take 1.3 s and 160 MB instead of 14.6 s and 10.6 GB.
  - *Large ABoxes with disjunctions:* the search copied whole label arrays at every choice. 24,000 individuals take 1.4 s and 3 GB instead of about 20 s and 18.5 GB.
  - *Rules with `--materialize`:* 120 individuals took 24 s, because the case search tried every candidate fact; one checked model now refutes the false ones. 400 individuals take 0.1 s instead of 28 s, as rule bodies are joined while variables are bound.
  - *Long successions of witnesses:* 400 in a row did not finish; 1,000 now take about 1 s.
- **Quadratic Horn saturation (since the engine functions were split):** merging the witnesses of a functional role copied the array of all links each time. Found by the growth tests; 8,000 generated classes take 1.3 s instead of 6.8 s (2.3 s before the split).
- **Horn engine first only where it helps:** it ran first on every Horn ontology, also where the coupled classifier needs no search and is faster. It now goes first only with inverse properties together with functional properties or cardinalities: `ore_ont_15203` 25.8 s → 15.4 s, `ore_ont_2302` 5.3 s → 4.1 s. `ore_ont_11629`, `ore_ont_9855` and `ore_ont_12432`, which need it, keep their times; `ore_ont_12012` takes 0.6 s longer.
- **Shared models:** the builder copied an array of all nodes for each new witness node, rescanned the whole graph for chains after each witness of a succession, and tried only one of its two seeds on every ontology with more than 8,000 critical nodes, which left more classes to the search. It now skips the second seed only when fewer than half of these nodes have an open disjunction. `ore_ont_15803` 46 s → 38 s, `uberon-base` 6.8 s → 5.3 s, `ore_ont_9944` and `ore_ont_6608` 4.1 s → 3.6 s.
- **Reused models with many candidates:** a class took its first model from another class even when that model brought thousands of superclass candidates, and models from earlier classes replaced the search for the class itself. `ore_ont_15344` went from 2.4 s to a timeout at 18 GB, and takes 3.1 s and 0.8 GB again. It is a new canary of `regression_gate.py`.
- **Threads waiting inside the local model check:** checking a small model with many chain pairs started tasks and waited for them, so the runtime kept hundreds of classes in memory at once. Only models of 4,096 nodes or more use tasks now.
- **ABox models from seeds:** `ore_ont_6132` and `ore_ont_9899` need these four models, but other ontologies built, grafted and checked them for nothing. One seed is now tried first, a seed stops as soon as it loses an individual, and it is not certified without all of them: `ore_ont_4911` 15.4 s → 9.3 s, `ore_ont_13647` 14.9 s → 8.7 s, `ore_ont_16457` 5.0 s → 3.5 s.
- **Slow taxonomies with many superclasses:** since the counted taxonomies are proved, the search for direct parents (`dominatedSet`) made the workers wait on each other, so 16 workers were slower than one: `ore_ont_11739` 1.8 s → 10.2 s, `ore_ont_5840` 0.3 s → 8.8 s, `ore_ont_8475` 17 s → 51 s, and `ore_ont_11085` did not finish in 60 s. They take 1.8 s, 0.3 s, 17 s and 32 s again. `ore_ont_2397` and `ore_ont_5840` are new canaries of `regression_gate.py`.
- **Names used only in SWRL rules:** `--materialize` could leave out facts about a class, property or individual that no axiom or declaration names, and still report `core_complete: true`. The names of the rules now count as declared (`Materialize.ruleDecls`), and the completeness claims range over them. The claim behind a realization now also states that its classes and individuals include all those of the document and its rules; before, it left the lists open.
- **Rules without named individuals:** `--classify` and `--materialize` of `ore_ont_15993` did not finish, because the case search materialized a lowering of rules that say nothing there. They take 0.1 s and 0.3 s again.
- **Wrong `SENTENCE_INDEPENDENT` when a rule computes with a value nobody asserted:** with an age of at least 18 and `size = age + 1`, a query for "size at least 19" was answered `SENTENCE_INDEPENDENT` (unverified), although it is entailed. Where the grounding of the rules is not exact and the exact search is undecided, queries, `--classify`, realization, `--explain` and the session now answer `UNKNOWN` instead of "not entailed", "consistent" or a hierarchy or type list that may miss something.
- **Session answers after a retraction:** a contradiction derived from an individual that only a retracted assertion named was kept, so `check_consistency` and `query` still said `INCONSISTENT_ONTOLOGY` with `lean_verified: true`. Stored proofs of the live engines are now checked against the active document, and the state is rebuilt when a contradiction survives a retraction.
- **Equivalence queries:** the bounded search and the EL route answered `SENTENCE_INDEPENDENT` when each half was, although both halves together can be inconsistent (`REFUTED`). The EL route now leaves such queries to the complete engine; the bounded search (custom limits only) reports `lean_verified: false`.
- **Queries about anonymous individuals on ontologies with rules** are decided for the ontology with its rules: "some individual is a `C`" follows exactly when adding `Thing ⊑ ¬C` leaves no model (`entC_someone`). `sabrina-session`, which refused them, answers them too.
- **Conclusion ontologies with shared anonymous individuals are now proved:** a group of assertions about a tree of anonymous individuals is rolled up leaf by leaf into one class assertion with the same models (`rollUpGroup?_models`), so these answers report `lean_verified: true`.
- **Conclusion ontologies with SWRL rules:** each group was decided with only its own named individuals, so a rule could miss an individual that another group names and the answer could wrongly be `NOT_ENTAILED`. Every group now uses the named individuals of the whole conclusion (`entailsWithRules_iff_groups`).
- **Non-minimal justifications with SWRL rules:** `--explain` minimized over grounded rule instances but printed source rules, so it could list a set containing another justification with `lean_verified: true`. It now searches the axioms and source rules themselves (`Services/Explain/RuleExplain.lean`); where that search is undecided, the old search answers with `lean_verified: false`.
- **`lean_verified: true` on answers without a theorem:** answers with SWRL rules over `owl:real` ontologies or non-real-safe built-ins, and rule-aware classifications whose proof checks failed, now report `lean_verified: false` (`sabrina-query` and `sabrina-session`, including answers from the session's consistency cache). The answers themselves are unchanged.
- **`--summary-only` is now proved end to end:** `classifyOntologyCompactELRuntime_correct` (`fast-el-parallel`) and `classifyOntologyModularRuntime_correct` (`el-core-modular`) cover the parallel class collector and normalizer, the simple-ABox reduction, the modular merge, and the counted arrays, including direct parents and equivalence groups. Auxiliary names are now also checked against the declared classes.
- **Everything `--classify` prints is now proved:** the class list, equivalence groups, direct parents and subsumption count were computed by eight separate unproved builders. One function, `ClassHierarchy.answer`, now derives them from the proved subsumptions (`answer_correct`; end to end `classifyOntologyFastRuntime_answer`, `classifyWithAbstractionRuntime_answer`, `classifyWithRulesV_answer`). `sabrina-session` and `--materialize` use it too.
- **Realization and materialization with SWRL rules through ABox abstraction are now proved (`Services/ABox/SWRLAbstraction.lean`):** the summary built before the rules are lowered had no theorem. `realizeLowered_correct` proves types and direct types exact for the ontology with its rules on every route; `materializeRuleSummary_sound` and `materializeRuleSummary_complete` prove the written axioms sound and complete, and the proved DL-safe pipeline now uses that route. `lean_verified` follows the theorems: `--materialize` under `swrltab` and `bounded-successor` is `true` only when every written axiom carries over from the lowering (`materializeLoweredRules_sound`).
- **ABox-abstraction materialization** tests its limit on equality candidates before the property-assertion checks, so an attempt that must fall back no longer runs them first.
- **Equivalence groups with SWRL rules** list every satisfiable class, as they do without rules; groups of one class used to be dropped on guarded lowerings.
- **ABox-abstraction classification** no longer puts unsatisfiable classes in equivalence groups or gives them direct parents.
- **`direct_parent_edges` in those summaries** no longer counts one edge for each unsatisfiable class.
- **Long `xml:base` repeated many times in RDF/XML (`8b5decd`):** cached relative-IRI resolutions per `xml:base` scope in both RDF/XML readers (`XMLParser.lean`, `StreamingXML/Primitives.lean`, `StreamingXML/DirectDecoders.lean`) and charged them against `iriExpansionBudget`, fixing the nightly round-trip failures from `2026-12-19`.
- **Parser fuzzing OOM on `sabrina-dev parse` output rendering (`2f1cd4b`):** nightly run `50608153585` hit 2,319 MiB SIGKILL on a 3.1 MB mutated RDF/XML input (10k distinct `ex:pN` attributes × 3 MB `rdf:about`) because `canonicalLines` materialized ~30 GB of flat Functional-Style Syntax strings for `stdout=DEVNULL`. `fuzz.py` now passes `--count-only`, dropping the reproducers to **33.5 MiB** (`fast`) and **162.1 MiB** (`reference`) in ~3.2 s.

## v1.4.12 (2026-12-19)

### Added

- **Byte-level OFN reader (`P-PARSE` stage 1):** `FunctionalSyntaxFast.lean` scans OWL 2 Functional-Style Syntax on demand from UTF-8 byte offsets without character arrays or token lists, matches keywords without string allocation, and interns every `<IRI>` and expanded prefixed name in a shared table. Wired as the fast OFN path (`parseFastRawWithId`, `sabrina-dev parse --reader fast`) while `FunctionalSyntax.lean` stays as `--reader reference`. On `ore_ont_15125` (33 MB), parse drops from 0.96 s to 0.32 s and peak RSS from 1.09 GB to 136 MB; on `ore_ont_1012` (146 MB), parse drops from 4.23 s to 1.52 s and peak RSS from 4.74 GB to 3.29 GB; on `ore_ont_15059` (577 MB), parse drops from ~16 s to 5.84 s and peak RSS from 15.4 GB to 1.60 GB (2.8× file size, fitting easily under a 10 GB cap).
- **Parallel OFN axiom parsing (`P-PARSE` stage 2):** for documents with bodies >= 1 MiB, `FunctionalSyntaxFast.lean` runs an allocation-free byte scan (`scanChunkBoundaries`) to split top-level items outside strings, `<IRI>`s, comments, and `PN_LOCAL_ESC` escapes, parses chunks in parallel via `Task.spawn` (up to `min numWorkers 16`, with borrowed `src` to avoid atomic refcount contention), and joins them in document order. With `--workers 16`: `ore_ont_15125` parse drops to 0.08 s (wall 0.29 s, 179 MB); `ore_ont_1012` parse drops to 0.40 s (10.5× vs baseline); `ore_ont_15059` parse drops to 1.49–1.61 s (wall 6.44 s, peak RSS 1.71 GB under 10 GB cap).
- **Byte-level Turtle reader (`P-PARSE` stage 3):** `TurtleParserFast.lean` scans W3C Turtle 1.1 on demand from UTF-8 byte offsets with zero-copy slice tokens, borrowed input, linear `Array` triple accumulation, and shared IRI interning, wired as the fast Turtle path (`ResidualAndAPI.lean`) while `TurtleParser.lean` stays as `--reader reference`. Exact `RDFGraph` parity on 317/317 W3C Turtle test files; on `ore_ont_15125` rendered as Turtle (51 MB), parse+map drops from 3.04 s to 1.71 s and peak RSS drops 6.5× from 1.67 GB to 259 MB.
- **Strict-typing trace marker and O(n) validator (`P-PARSE` stage 4):** added the `strict_typing` trace marker across the CLI (`OFNQuery.lean`, `Query.lean`, `SessionMain.lean`) and replaced the quadratic `List.contains` scans in `StrictTyping.lean` (`checkTyping`, `diagnoseTyping`, `listsDisjointFast`) with `Std.HashSet.ofList`, proved equivalent to `TypingValid` via `Std.HashSet.contains_ofList`. With `--strict-owl2dl --workers 16`: `ore_ont_15125` `strict_typing` drops 31.5× from 4.32 s to 0.14 s (wall 4.63 s → 0.45 s); `ore_ont_15059` (577 MB, 3.14M axioms) completes `strict_typing` in 2.85 s (wall 9.09 s, peak RSS 1.71 GB under 10 GB cap).
- **The CLI reads OFN and Turtle with the byte-level readers.** `sabrina-query` and `sabrina-session` parse every OFN and Turtle document, imports included, through `parseFastRawWithId`, and pass `--workers` on to the parallel OFN reader; the reference readers remain for `sabrina-dev parse --reader reference` and the differential tests. The 1 671 ORE 2015 files under 20 MB parse to identical ontologies with both OFN readers, and a 120-file classification A/B gives identical answers. End to end, `ore_ont_15125` takes 0.30 s instead of 1.41 s and `ore_ont_16315` parses in 44 ms instead of 487 ms.
- The `seed_dist` trace marker of the critical-ABox search reports the queue size (`qsize`) and node count (`nodes`).
- `CLI_USAGE.md` states the IRI-expansion limit next to the entity-expansion one.

### Changed

- `ROADMAP.md` lists only open work: the diagnosis of the undecided ORE 2015 and OBO ontologies, grouped by the stage that takes the time, with the modules that address each group; the remaining parser-assurance and parser-speed work; the module and open architectures; the known issues.

### Fixed

- **Critical-ABox search ran out of memory on large ABoxes.** The coupled engine's search (`searchSatAux`) called itself from inside its loops, so every deterministic step kept the previous search state alive: `ore_ont_8480` (7 MB, 19 086 individuals) reached 16 GB in 10 s at 3.2 MB per step. A step now returns a tail call that runs after its loops unwind (`SatStepRes.tail`). The node scans that find the next open obligation also kept stepping over every clean node; each priority now keeps bounds on its dirty nodes (`SatState.dirtyB`, from 512 nodes) and jumps between them (`SatState.nextDirty`). `ore_ont_8480` is classified, identical to Konclude's hierarchy (20 s with the two changes below).
- **Critical-ABox search copied whole per-node arrays on every step.** A step builds its next state while its loops still hold the current one, so the first write to each per-node array copied it, and so did every edge pushed onto the deferred chain logs. The arrays a step writes (`out`, `inn`, `nextGroup`, `hasChainEdge`) are now stored in chunks of 64 (`ChunkArray`), so a write copies one chunk; `nodeDirty` is a byte array with per-chunk counts of each priority bit (`DirtyArray`), so scans skip clean chunks; chain logs past 1 024 entries turn into a full chain rebuild; the node-first order visits only dirty nodes. The first step budget per variant is now at least 24 steps per root even above `critABoxBudget`: with 43 497 roots, all four variants used to run out at the cap. With this change `ore_ont_16315` (43 497 individuals) is classified, identical to Konclude's hierarchy, with a 4 GB peak.
- **Large critical ABoxes spent most of their time on repeated work.** Propagation re-adds labels a node already has far more often than new ones (initial labels come from saturation, already closed under the TBox); `SatState.addLabel` now returns at once, inlined, for an unmerged node that has the label, before resolving roots (`addLabelSlow` does the rest). A label marks a node's neighbours for `.max` deciding only when it can change that decision (a `.max` qualifier, its dual, or a nominal: `maxNbrRel`). The kernel's graft (`graftNodeOf`) looked up each `nodeOf` entry in the list of nominal overrides, quadratic with 43 000 overrides; it now builds a hash index once (`overrideIndex`, proved equal to `overrideLookup`). `ore_ont_16315` takes 50 s; `ore_ont_3087`, `ore_ont_7557`, `ore_ont_1199` and `ore_ont_10568` (74 000–98 000 individuals), which timed out, are classified in 95–146 s with 6–11 GB, all identical to Konclude's hierarchy; `ore_ont_11477` is 14% faster.
- **The RDF writers merged a document's anonymous individual with a node of their own.** The writers name the blank nodes they create `enc_0`, `enc_1`, …, and wrote a document's anonymous individuals under their own labels, so `_:enc_1` became the same node as the writer's second one (in the nightly round trip, the facet cell of a datatype restriction, which the reader then rejected). Labels starting with `enc` are now written as `encu` + label, in the axiom and annotation writers; the kernel-checked theorem `owl2_rdf_anon_fresh_label_roundtrip` covers the case (nightly round trip, seed 50470605201).
- **A long prefix or namespace used by many names could exhaust memory.** A 2.4 MB RDF/XML document declaring a 1 MB namespace and 100 000 attributes in it expands to about 100 GB of IRIs; both RDF/XML readers passed 22 GB before they were stopped (nightly fuzzing). Every reader now counts the bytes of the expansions it computes (prefixed names, XML qualified names, Turtle relative IRIs) and refuses a document past ten times its size and at least 10 MB (`iriExpansionBudget`), as it refuses entity expansion; the fuzzing document is refused in 0.1 s. Both RDF/XML readers now expand each attribute name once per namespace scope, as they did element names. No ontology in the corpus comes near the limit: with it lowered to the document's own size and no floor, none of 9 009 parses was refused (the 1 920 ORE 2015 ontologies with both readers, and the corpus's and the rendered ORE Turtle and RDF/XML files). Fixtures `expansion-bomb.{ttl,ofn,rdf}` and `expansion-bomb-base.ttl`.
- **The RDF-to-OWL mapping copied its state for every consumed triple.** Passes 3 to 5 kept a copy of the mapping state (`let st ← get`) while they marked triples consumed and cached blank-node class expressions, so each of those writes copied the consumed-flags array or the cache: 60% of the time on a 6 MB Turtle ontology. The declaration lookups now read the current state. Turtle parses take half the time (`ore_ont_16800` as Turtle: 0.61 → 0.30 s with the fast reader, 0.80 → 0.46 s with the reference one); the reference RDF/XML reader gains 25%.
- The round-trip test's canonical form colours blank nodes after removing duplicate lines: `r(a, _:x)` and `ObjectInverseOf(r)(_:x, a)` are one RDF triple, and the duplicate gave `_:x` another colour (seed 777).
- **Five ontologies regressed to timeouts from v1.4.11.** `ore_ont_4141`, `5544`, `10929` and `4572` were routed to the ABox-abstraction classifier by the wider trigger added in 903c2a4 (`ont.length ≥ 50000` and ≤ 200 classes), where `preRefineRL` ran quadratic propagation and the summary classifier stalled on 444–1118-node summaries. The trigger is back to the original `ont.length ≥ 500000` as in v1.4.8; the four ontologies classify in 1–13 s again with `hybrid-fast`. `ore_ont_8737` (472 MB, 2.5 M axioms, 136,612 classes) was routed to `el-core-modular` where `classifyParallelELCore` stalled; the route now caps at 2 M axioms, past which `hybrid-fast` decides it in 18 s. (Nightly benchmark `2026-12-19`.)
- **`subsumption_count` differed between engines.** `hybrid-fast` counted every (sub, sup) pair in `ClassHierarchy.subsumptions`, including the pairs from an unsatisfiable `sub`, while `fast-el-parallel` and `el-core-modular` used `CompactELHierarchy.superClasses`, which excludes unsatisfiable classes by construction. Both routes now report the same count (entailed pairs with satisfiable `sub`), matching Konclude's convention. Hierarchies and `direct_parent_edges` were already identical.

## v1.4.11 (2026-12-19)

### Added

- **Optimized release builds:** `lake build -R -K release=true` compiles with profile-guided optimization (`pgo/sabrina.profdata`, written by `scripts/pgo_profile.py`) and, on Linux and Windows, ThinLTO with identical code folding. On the regression canaries outside the training set, classification is 12% faster (−10% on `mondo-base`, −4% on `ore_ont_3133`), with identical answers; binaries are about 8% larger. The release workflow builds with it. Flags tried and left out: `-Os` (−6% size, 1–2% slower), `-march=x86-64-v3` and non-PIC code (no measurable gain).
- **Parser conformance gates** (benchmarks/parser-conformance), phase 2 of the parser assurance plan. They run the W3C RDF 1.1 Turtle and RDF/XML test suites against their expected graphs, and check the W3C OWL 2 test documents three ways:
  - FSS against RDF/XML;
  - the streaming against the reference RDF/XML reader;
  - SABRINA's RDF graph against rdflib's.

  Known failures are listed with a reason in `expected_failures.json`. Results are in benchmarks/parser-conformance/README.md.
- **Round-trip and metamorphic parser tests** (`roundtrip.py` in benchmarks/parser-conformance), phase 3 of the parser assurance plan. A generator independent of SABRINA writes random ontologies over every OWL 2 constructor, with the parse SABRINA must give. 20 properties are checked per document:
  - both OFN readers give the expected axioms, also after changes of prefixes, whitespace, comments, order and blank-node labels;
  - the OFN, Turtle and RDF/XML writers' output reads back as the same ontology, and rdflib reads it as the same graph;
  - rdflib's serializations, and RDF/XML written with every abbreviation of the syntax, read the same with every reader.

  Failures are shrunk to a minimal document. Known bugs are listed as generator features in `expected_failures.json` and probed on their own.
- `sabrina-dev parse` prints a document's canonical parsed ontology, with either reader. `sabrina-dev graph` prints its RDF graph as N-Triples. `sabrina-dev render` writes a document with the `--materialize` writers.
- `parseTurtle` and `parseRDFXML` take an optional base IRI. A document without `@base` or `xml:base` resolves relative IRIs against it.

- **Parser checks in CI and nightly** (phase 5 of the parser assurance plan). Every push runs the W3C RDF suites, the OWL cross-syntax checks, 200 round-trip documents, 2 000 fuzzing mutants and `fixtures.py`, with fixed seeds. `fixtures.py` holds regression fixtures in packages/sabrina/tests/data/parser, one per bug fixed, plus stress inputs of about 4 MB per scaling family. The nightly workflow repeats the round trips, fuzzing and scaling with a new seed and uploads findings. `rdflib` is pinned in benchmarks/parser-conformance/requirements.txt.
- **Parser fuzzing** (`fuzz.py` in benchmarks/parser-conformance), phase 4 of the parser assurance plan: mutation fuzzing of both readers for crashes, panics, hangs and memory blow-ups, and a scaling check that parses 47 families of valid documents at doubling sizes to find time that grows faster than the input.

### Fixed

- **A long prefix used many times** (found by fuzzing in CI): the Turtle and OFN readers built a new copy of a prefixed name's IRI at every use, so a 600 KB Turtle document with a 100 000-character prefix needed over 12 GB. Each distinct name (and, in Turtle, each relative IRI) is now expanded once and shared. The reasoner had the same cost after parsing: `aboxSeeds` keyed individuals by `reprStr`, quoting the whole IRI for every assertion (1000 assertions with a 100 KB IRI: 8 s and 700 MB, now 0.25 s and 27 MB). The parser fixtures now also check that every fixture parses within 256 MiB.
- **Sorting with many equal keys was quadratic:** Lean's `Array.qsort` puts every key equal to the pivot on one side. The sorts whose inputs can have many equal keys (ABox summary groups, `dedupSortNat`, three in the Horn canonical model, `sabrina-dev parse`) use `Array.mergeSort`; 100 000 repeated assertions took over 60 s, now 27 s, the time to hash each copy of the 300 KB IRIs. `sabrina-dev parse` lists a repeated axiom once.
- **Invalid RDF accepted:** both W3C RDF 1.1 syntax suites now pass in full (Turtle 313/313, RDF/XML 166/166). The 58 invalid documents the readers accepted are refused:
  - RDF/XML, in both readers: reserved names used as node elements, property elements or attributes (`rdf:li` as a node, `rdf:Description` as a property, `rdf:ID` as an element, the removed `rdf:aboutEach`, `rdf:aboutEachPrefix` and `rdf:bagID`, a nested `rdf:RDF`); `rdf:ID` and `rdf:nodeID` values that are not NCNames; the same `rdf:ID` twice; `rdf:parseType` together with `rdf:resource` and other attributes;
  - Turtle: `\u` escapes to surrogate code points (read as U+0000 before); spaces, `{`, `}`, `|`, `^`, `` ` `` and `"` in IRIs, raw or escaped; literals as subjects; malformed language tags; local names starting with `-`; prefixes ending in `.`; exponents without digits.
- **Parse time quadratic in the input**, found by the fuzzer, in 25 of 94 family-reader pairs; all now scale linearly:
  - deep nesting and wide `ObjectUnionOf` / `ObjectIntersectionOf` in OFN, through the Functional-Style renderer (also used by `--materialize`): 10⁶ nested levels took over 120 s, now about 1 s;
  - documents declaring thousands of prefixes, in the OFN and Turtle readers;
  - many triples on one subject, in the reference RDF mapping;
  - long `rdf:List`s (`owl:unionOf`, `rdf:parseType="Collection"`), in both mappers;
  - nested elements in `rdf:parseType="Literal"`, in both RDF/XML readers;
  - thousands of `xmlns:` declarations, in the reference RDF/XML reader.
- **Relative IRI resolution now follows RFC 3986 §5.2** in the Turtle reader and both RDF/XML readers. Before, `.` and `..` segments were kept, `//host/x` was read as a path, `?q` was resolved against the directory, and a base with an empty path (`http://example.org`) dropped the `/`. Documents with such relative IRIs named different entities than they denote. Found by the parser conformance gates; seven W3C RDF tests now pass.
- **RDF/XML containers and reification:** both RDF/XML readers number `rdf:li` as `rdf:_1`, `rdf:_2`, … per node element, and reify a statement whose property element has `rdf:ID` (the four `rdf:Statement` triples). 24 more W3C RDF/XML tests pass.
- **`InverseObjectProperties(ObjectInverseOf(s) r)`** is read back from RDF. It is written as two `owl:inverseOf` triples on one blank node; the mapping dropped both.
- **Format detection** accepts whitespace between `Prefix` or `Ontology` and the parenthesis. A Functional-Style document starting `Ontology (` was read as Turtle and rejected.
- **The streaming RDF/XML reader** reads an `owl:imports` or `owl:versionIRI` whose object is a nested node element, as the reference reader does; it refused the document.

- **Turtle reader:** reads four valid forms it rejected: repeated `;` in a predicate-object list, `%`-escapes in local names (kept as written, as Turtle specifies), non-ASCII characters in blank-node labels, and doubles such as `123.E+1`. Ten more W3C Turtle tests pass; every valid document of the Turtle and RDF/XML suites is now read correctly.
- **The writers behind `--materialize`** write the ontology they are given. Found by the round-trip tests:
  - OFN literals escape `"` and `\` (the output was unreadable or lost a backslash);
  - Turtle and RDF/XML write equivalences and `SameIndividual` with three or more members (they were omitted);
  - Turtle writes a local name ending in `.` as a full IRI (the file was unreadable);
  - RDF/XML splits a predicate at its longest XML name, Unicode included (`…/r/x3` was written `…/r/x3prop` when the name was not plain ASCII);
  - blank-node labels that differed only in punctuation are no longer merged;
  - RDF/XML writes a carriage return in a literal as `&#13;` (other readers saw a line feed).

### Changed

- The Turtle and RDF/XML readers refuse documents the specifications reject, which they used to read (see Fixed): an ontology file with, for example, spaces in a Turtle IRI or one `rdf:ID` on two elements now fails to load with a parse error naming the problem.
- Both RDF/XML readers refuse a document whose declared entities expand to more than ten times its size and more than 10 MB ("billion laughs"): such a 1 KB document used to expand to gigabytes. The limit counts only `<!ENTITY>` substitutions, not character references or `&amp;` and the other predefined entities.
- `--materialize --format rdfxml` answers `UNSUPPORTED`, with the reason, when RDF/XML cannot express the result: a property IRI with no XML name at its end (`…/r/3`), or a literal with a character XML 1.0 forbids. It used to write a different IRI or an invalid file. Turtle and Functional-Style Syntax express every ontology. `renderRDFXML` and `renderMaterialized` return `Except String String`.
- **CI and releases:**
  - Workflows run with read-only tokens by default; only the jobs that publish or push get write access.
  - A new push cancels the CI run it supersedes, and every job has a time limit.
  - Release binaries carry signed build provenance (`actions/attest-build-provenance`), checked with `gh attestation verify`.
  - Dependabot proposes updates to the GitHub Actions weekly.
  - A nightly workflow runs the full W3C OWL 2 test suite (350 runs).
  - `scripts/check_doc_names.py`, run in CI, checks that the code names and paths quoted in README, ROADMAP, ARCHITECTURE and CLI_USAGE still exist.

## v1.4.10 (2026-12-18)

### Added

- **Certified CEGAR materialization for DL-safe rules with any concrete grounding** (`Services/ABox/MaterializeCertify.lean`). When the proved rule pipeline declines (inexact grounding, a grounding over budget), `--materialize` keeps every rule lazy: the rule-free pipeline runs on the ontology plus the ground instances of violated rules, and every candidate of `SWRLCoreComplete` is then either reached by a checked chain of hierarchy facts of the input and the output, or refuted by a verified model of the ontology in which the rules hold (from a pool of models with proved hash indexes, grown by probes). Unreached sub-data-property pairs no model refutes are decided by `subDataRuleCheck`. `materializeCertified_sound_complete` proves the consistency verdict, soundness and `SWRLCoreComplete`. The response carries `"rule_reduction": "certified-cegar"` and `core_complete: true`. On ORE, `ore_ont_714` (0.3 s), `ore_ont_15993` (0.4 s), `ore_ont_8250` (16 s) and `ore_ont_7345` (95 s) now materialize with proved completeness; before, they gave UNSUPPORTED or timed out.
- **Sub-data-property pairs under rules that name anonymous individuals (`Services/Rules/SWRLReduction/SubDataRules.lean`):** `satisfiesDLSafeRule_withAnonymous_agree` proves that a rule holds the same way under two assignments of anonymous individuals that agree on the ones it names, so `subDataRuleCheck` and `subDataRuleRepCheck` pick a witness document fresh for the ontology and the rules (`freshRuleAnonDoc`) instead of declining every rule with an anonymous individual.
- **Sub-data-property pairs under rules that copy a value into the head (`Semantics/Rules/DataRelabel.lean`, `Services/Rules/SWRLReduction/SubDataRules.lean`):** when the data-value CEGAR check does not decide a pair, `subDataRuleRepCheck` decides it on branches with the witness value fixed to representative literals. `modelsWithRules_swap` proves that swapping two data elements that agree on every data range of the ontology and the rules keeps a model; the representatives' cells and their coverage are proved by `decideRealOntology?` (`repCover_sound`). Rules whose built-ins compare two data variables still decline.
- Materialize responses report `core_complete`: whether a completeness theorem covers the run (`materializeRuleFreePipeline_sound_complete` without rules, `materializeDLSafeSWRL_sound_complete` with rules). When it is `false`, `completeness_unproved` says why the proved rule pipeline declined or that the rule profile has no proof. With rules on the fallback route, `assertions_complete` is now `false`: the engines' proof there is about the rule lowering, not the rules.
- **Sub-data-property completeness under DL-safe SWRL rules (`Services/Rules/SWRLReduction/SubDataRules.lean`):** pairs whose sub-property a rule with data variables reads are no longer left to the lowering, which can miss them. `subDataRuleBranch_sat_iff` reduces each pair to the consistency of a fresh witness property (`t ⊑ r`, `DisjointDataProperties(t s)`, an anonymous `t`-value) with the ontology and the rules, and `subDataRuleCheck` decides it with the data-value CEGAR check. `materializeDLSafeSWRL_sound_complete` now proves every entailed `SubDataPropertyOf` written; undecided pairs send the input to the earlier route. Sub-object-properties carry over from the lowering (`lowered_entails_subObject_complete`). The ORE SWRL samples give identical output.
- **Proved `--materialize` with DL-safe SWRL rules (`Services/ABox/SWRLMaterialize.lean`, `Services/Rules/SWRLReduction/LoweringTransfer.lean`, `CLI/OFNQuery.lean`):** the DL-safe route now runs `materializeDLSafeSWRLPipeline`. It lowers the rules with a guard class, runs the proved rule-free engines on the lowering, and writes only guard-free axioms, together with the ground property facts of the lowering. `materializeDLSafeSWRL_sound_complete` proves the consistency verdict exact and every written axiom entailed under the rules. It also proves that sub-classes, types, same individuals and sub-object-properties are complete. Sub-data-properties are complete unless the sub-property is read by a rule with data variables. Property assertions are complete when `assertions_complete` is true. Sub-property completeness carries over from the lowering through `lowering_complete_model`, which states the lowering's completeness as an explicit model. The sub-data-property pass is the verified `subDataStep` on the lowering; before, it took unverified rule-aware verdicts. The pipeline checks exact concrete grounding, guard freshness and signature coverage, and falls back to the earlier route otherwise. On the ORE SWRL samples, output is identical; `ore_ont_16630` takes 0.24 s instead of 0.14 s.
- **Proved-complete runtime fallback for the core categories (`Services/ABox/RuntimeComplete.lean`, `Services/ABox/Materialize.lean`):** `materializeOntologyRuntime_core_complete` proves that the fallback engine writes every entailed sub-class, type, sub-object-property and same-individual axiom. Its class and type filters now get the `subMissingFrom`/`typeMissingFrom` repairs. Sub-object-property candidates are dropped only on a refuting checked model; each group of missing pairs gets fresh individuals in a module model, retried on the ⊥-module. Same-individual candidates are the pairs sharing a world in the verified model. `materializeRuleFreePipeline_sound_complete` now gives `MaterializeCoreComplete` on every consistent run. Output and timings on the ORE fallback samples are unchanged.
- **Top-level `--materialize` completeness specification & CLI glue proofs (`Services/ABox/MaterializeComplete.lean`, `Services/ABox/Materialize.lean`, `CLI/OFNQuery.lean`):** defines the 7-category specification `MaterializeComplete opts o decls out` under `realDatatypeMap`, proves that `filterFreshInferred`, `boundedRecheck`, and `selectSubProperties` (`filterAndSelectMaterialized`) preserve completeness, and proves `materializeRuleFreePipeline_sound_complete` for the full rule-free `MATERIALIZED` pipeline whenever `assertions_complete: true` (ABox-abstraction and coupled engines; the `materializeOntologyRuntime` fallback always sets `assertions_complete: false`). No real-free hypothesis: the ABox-abstraction soundness and completeness theorems hold on every rule-free ontology. When `materializeSubDataProps` declines on a rule-free input, the per-pair sub-data-property fallback now writes a pair only on a verified verdict (`subDataFallback_spec`) and answers `UNSUPPORTED` otherwise; before, it took unverified verdicts.
- **Proved-complete sub-data-property materialization (`Services/ABox/SubDataComplete.lean`, `Services/ABox/Materialize.lean`):** `materializeSubDataProps_complete` proves end-to-end completeness under `realDatatypeMap` for every entailed `SubDataPropertyOf(r, s)` between distinct named data properties, covering `checkTiered`, certified-classification pruning (`coupledDataCleared`, `coupledDataPairs`), and ⊥-module / disjoint-union model pruning (`groupDataWitness`, `groupDataRefuted`, `dataWitnessSupers`, `subDataRefuted`, guarded by `disjointUnionSafe` and `tctxCovers_build`).
- **Proved-complete ABox-abstraction materialization (`Services/ABox/ABoxAbstraction.lean`, `Semantics/OWL2/ABoxAbstraction.lean`):** `materializeWithAbstractionRuntime_complete` proves end-to-end completeness under `realDatatypeMap` for all six materialized categories (`SubClassOf`, `ClassAssertion`, `SubObjectPropertyOf`, `SameIndividual`, `ObjectPropertyAssertion`, and `DataPropertyAssertion` up to value equality), using `CoupledMaterialize.coupledMaterializeWith` for certified summary upper bounds, `subMissingFrom`/`typeMissingFrom` coverage repairs, and the `dupInd` bisimulation (`no_sameInd_of_noEquality`) for equality-free ontologies.
- **Proved-complete hierarchy, types and same-individuals in `--materialize`:** on the coupled engine, `coupledMaterializeWith_complete` proves that the asserted plus written axioms entail every entailed `SubClassOf` between classified named classes, `ClassAssertion` of a named individual, `SameIndividual` and `SubObjectPropertyOf`, in the default (direct) and `--all-inferred` modes. The untrusted direct filters are checked against the exact closure (`rawComplete`), and any pair they would lose is written.
- **Proved-complete property assertions in `--materialize` (`Services/ABox/CoupledMaterialize.lean`, `Engines/Coupled/UnsatProof.lean`):** the coupled engine checks its untrusted candidates in the same classification (one check class per individual, over fresh super-properties of blocks of the properties, and one per data property, normalized to `rdfs:Literal` when empty) and reruns with every property for the individuals a check names, with CSP-guided `dataAnte` branching in `UnsatProof.lean` certifying data-check refutations (`ore_ont_15030` now certifies on the first pass with `assertions_complete: true`). When the checks pass, the response sets `assertions_complete: true`, and `coupledMaterializeWith_assertions_complete` proves that every entailed object property assertion, and every entailed data property assertion up to a literal with the same value, is in the output.
- **Full W3C OWL 2 test suite runner (`benchmarks/w3c-owl2-conformance/run_w3c_suite.py`, `w3c_suite.py`):** all 350 approved DL / Direct-Semantics runs (169 consistency, 97 inconsistency, 75 positive and 9 negative entailment), in every premise syntax, scored as in OWL 2 Conformance §2.2. Result: **350 / 350 pass, 0 wrong, 0 timeouts** in 22 s (16 workers), 347 `lean_verified` (78/78 FSS, 327/329 RDF/XML; only the two malformed official `New-Feature-Rational-002/003` RDF/XML lists are declined, and both pass in FSS). See the benchmark README.
- **Conclusion-ontology entailment (`Semantics/OWL2/ConclusionEntailment.lean`, `CLI/OFNQuery.lean`):** `--query` accepts a whole ontology document as the conclusion. Its axioms are split into groups sharing anonymous individuals, with `entails_iff_groups` proving that entailment of the conclusion is entailment of every group; tree-shaped groups are rolled up into one class assertion (answer then not `lean_verified`).

### Fixed

- **Wrong consistent verdicts with rules under inexact grounding:** where DL-safe rules ground their data variables only on candidate literals and the data-value CEGAR check cannot decide consistency, `--classify`, `--realize`, `--materialize`, `--explain`, entailment queries and the session reported the lowering's unproved "consistent" (`lean_verified: false`). An ontology whose anonymous data value, forced above 5, is copied by a rule into a property disjoint from its own was reported consistent although it is inconsistent. These runs now answer `UNKNOWN` with a reason; entailed and inconsistent verdicts of the lowering, which hold, are still returned. No verdict changed on the 22 ORE SWRL samples.
- **The `--materialize` completeness theorems for sub-classes, types, same individuals, sub-object-properties and sub-data-properties were vacuous:** `MaterializeCoreComplete`, `MaterializeComplete`, `SWRLCoreComplete` and the engine theorems stated "the input plus the output entail every entailed axiom", which holds for any output, since the input alone entails it. They now state that every entailed axiom follows from the *hierarchy facts* of the input and the output (`Semantics/OWL2/HierarchyFacts.lean`: the named atomic `SubClassOf`, `EquivalentClasses`, `ClassAssertion`, `SameIndividual` and sub- and equivalent-property axioms), and, with rules, without the rules. `completeness_not_vacuous` shows an entailed sub-class axiom that an empty output misses. The proofs already relied only on the written atomic axioms; they now say so. `subPairsOf` reads `EquivalentClasses` only when every member is named. With rules, the guard-free hierarchy facts of the lowering are written, and the proved pipeline checks that the guard class appears in no hierarchy fact but its own assertions (`guardFactsOk`). Output is unchanged on the ORE SWRL samples and on a sample of rule-free ORE ontologies. `core_complete: true` now carries this meaning.
- **Wrong unverified consistency verdicts with rules that copy data values:** with inexact concrete grounding, `--classify`, `--realize`, `--materialize`, `--explain`, entailment queries and the session's `classify` / `realize` / `explain` reported the lowering's verdict, which grounds data variables only on candidate literals and can miss rule instances. For example, `DataSomeValuesFrom(:dF DataOneOf("6"^^xsd:integer))` with `dF ⊑ r`, `DisjointDataProperties(dF s)` and `r(?x, ?v) ∧ swrlb:greaterThan(?v, 5) → s(?x, ?v)` was reported consistent (`lean_verified: false`). Where the lowering finds no inconsistency, the data-value CEGAR check now decides it (`cegarRefutesInexact`, `decideWithSWRLDataCegar_sound`), and an inconsistency it proves is answered verified; explanations are shrunk against it. On the ORE SWRL samples it runs on 2 of 22 inputs, at about 150 ms each.
- **`--materialize` wrote indirect `SubObjectPropertyOf` axioms by default** ([#1](https://github.com/TheHugoHypothesis/sabrina-reasoner/issues/1)): the object-property hierarchy now follows the class hierarchy, with only direct super-properties by default and the full closure under `--all-inferred` (JSON option `all_sub_object_properties`). Only already-verified axioms are dropped (`Materialize.selectSubProperties`). `CLI_USAGE.md` lists what is written in each mode.
- **`--materialize` did not write inferred `SubDataPropertyOf` axioms:** the data-property hierarchy is now materialized, direct super-properties by default and the full closure under `--all-inferred` (JSON options `all_sub_data_properties`, `include_sub_data_properties`). `negateQueryBranches` gains an exact case for `SubDataPropertyOf` through a fresh data property (`subData_branches_sat_iff`), every output axiom is proved entailed (`Materialize.materializeSubDataProps_sound`), and the direct filter is proved to lose nothing (`Materialize.selectSubProperties_entails`: asserted plus default output entail the full output). Candidates are pruned by checked models of modules and certified classification; on ORE ontologies with up to 159 data properties the pass takes under 3 s, and its answers agree with Konclude on every pair checked.
- **Silently dropped RDF triples:** OWL 1 `owl:intersectionOf` / `unionOf` / `complementOf` / `oneOf` on a named class was not mapped (now `EquivalentClasses`, OWL 2 Mapping to RDF §3.2.5 backward compatibility), and 29 W3C runs were answered wrongly yet `lean_verified`. In lenient mode, any triple the mapping does not consume now sets `unmapped_triples` and `lean_verified: false`.
- **`rdf:parseType="Literal"` values** are the exclusive canonical form of the content with in-scope namespaces (`canonicalizeXMLLiteralIn`), so equal XML literals compare equal (`miscellaneous-202/203/204`).
- **Ontology header:** an `owl:Ontology` node used only as the object of `owl:priorVersion`, `owl:backwardCompatibleWith`, `owl:incompatibleWith` or `owl:imports` no longer names the document, which had broken import resolution (`miscellaneous-001`).

### Changed

- **Faster sub-data-property witnesses in `--materialize`:** `groupDataWitness` chunks are sized to the workers (at most 8 properties each, `spreadChunk`) and split retries run in parallel; `ore_ont_8417` went from 19.6 s to 10.7 s with identical output.
- **Checked `SROIQ(D)` tableau search & consistency pipeline (`Calculi/Tableau/SROIQD/`, `Procedures/Classification/Hierarchy.lean`, `Strategy/Pipeline/Runtime.lean`):**
  - Successors-first rule ordering with replayable refutation certificates, nominal unit propagation (`nomRefuted`), positive-nominal semantic branching with inequality propagation into `Branch.unequal`, and binary-nominal-first disjunction ordering (solving `description-logic-501` in 44 ms / 541 visits and `-502` in 381 ms / 5,209 visits).
  - Definition-aware untrusted model repair (`repairNamedSups`, checked via `checkModel`), fast untrusted search-guidance evaluator, and successor-only `eval?` for `∃`/`∀` with updated `eval?_sound` proof.
  - Proof-carrying `proposeCheckedWithVisits` avoids replaying the full tableau search to certify UNSAT refutations; small consistency-only queries (`outputClasses? = some []`) run a fast bounded tableau probe (`tryTableauConsistency`) before the classification engines, with a 2-round deepening fallback in `fastConsistencyCheck`.
  - Lazy `fallbackUnsat` thunk in `SWRLReduction/DataAndCEGAR.lean` avoids redundant eager consistency checks on each CEGAR round.
- **Repository cleanup:** removed the bundled BFO/GO fixtures, the 2025 six-track harness (`run_eval.py`, `run_track5_obo.py`, `run_track6_exact_owl2dl.py`, Java `java-harness`, `workloads/`, `snapshots/`, `EXPRESSIVE.md`) and the static `results/` snapshots. The repository no longer carries third-party ontologies; `run_ore_bench.py` and `regression_gate.py` take external corpora via `ORE_CORPUS_DIR` / `SABRINA_CORPUS_DIR` (`--corpus-dir`) and `KONCLUDE_BIN_DIR`. Kept: W3C conformance gate, boundary audit + counterexamples, synthetic scaling suites.

### Removed

- `Kernel/IncrementalCheck.lean` and `Calculi/Saturation/Horn/NegRefute.lean`: no module has imported them since the completion-graph cache and the v1 pair pipeline were retired. `extendCBModel` and `insertSortedNat` in `Horn/Canonical/Builder.lean` went with them (their only user was the incremental check). `Verification.lean` drops eight imports already reached through `Sabrina`.
- 29 definitions and 24 lemmas that nothing used, among them `consistentBySWRLFast?`, `checkComponentBatches`, `proposeSeededCanonicalModel`, `addPrivateTree`, `groundRuleWithDataBuiltins`, `directSubProperties`, the `negativeDataAntecedent`/`unsupportedAntecedent` gates left from the removed `noNegDataAnte` check, the old Horn witness-sharing helpers (`witnessFor`, `backSensitiveRoles`, `mkCBModel`) and the saturation-graph helpers `State.replaceEdges` and `PathConsequences.stepBack`.

### Changed (layout and release)

- The eleven `*Examples` modules moved out of `Calculi/Tableau/SROIQD/Termination/` into their own library, `SabrinaExamples` (`packages/sabrina/examples/`). `check_layers.py` rejects any `Sabrina` module that imports it. `Verification.lean` still builds them.
- Releases ship macOS arm64, macOS x86_64 and Windows x86_64 binaries next to Linux x86_64. `build-binaries.yml` builds and tests every platform (test library and W3C gate against the binaries) and uploads them; `release.yml` publishes all of them with one checksums file. Every platform gets the small binaries (~30 MB instead of ~145 MB): the Linux-only `--defsym` alias is replaced by `WorkspaceCLI/lean_init_shim.c`, a two-line object that defines `lean_initialize` as the runtime-only initializer and works with any linker. CI actions moved to their Node.js 24 versions (`checkout@v7`, `setup-python@v7`, `upload-artifact@v7`, `download-artifact@v8`). The W3C gate and `sabrina-dev` handle `.exe` names and `NUL`.
- Releases: `scripts/bump_version.py` sets the version in both lakefiles, `CITATION.cff` (with `date-released`) and the package README; the new **Prepare release** workflow bumps, updates CHANGELOG, commits, tags and calls the release build. `release.yml` checks the version files against the tag and bumps them on `main` after a hand-pushed tag. CI checks the version files agree. The root lakefile (was 1.4.8) and `CITATION.cff` (was 1.2.3) now say 1.4.9.

## v1.4.9 (2026-12-15)

### Added

- **Certified EL-Core ⊥-locality modular classification (`Strategy/Pipeline/ELCoreModular.lean`):** formally proved `validBotModule_of_el_split`, `elLocal_unsat_iff`, `elLocal_sub_iff`, and `resModule_sub_iff` over arbitrary `DatatypeMap`. Large mostly-EL++ ontologies (≥ 50k axioms, ≥ 25k classes) classify their EL++ core in parallel (`ParallelEL`) and only the residual non-EL ⊥-module with the full classifier, solving all 5 83k-class `ore_ont_4208`-family ontologies in 10.9–20.4 s at 1.1–1.3 GiB RSS (previously >60 s / 25–26 GiB OOM).
- **Certified positive-monotone object-property erasure (`univObjProp_erasure_exact` in `ELCoreModular.lean`):** proves over arbitrary `DatatypeMap` that `Symmetric` / `Transitive` / `Reflexive` / `InverseObjectProperties` axioms on non-bottom object properties occurring only in positive positions can be erased without changing consistency or named class subsumptions. Solves `ore_ont_7246` (70k classes, 13.2 s), `ore_ont_7507` (78k classes, 15.0 s), and `ore_ont_345` (90k classes, 16.7 s).
- **Certified EL++ simple-ABox separation and large-ABox classification sandwich (`Strategy/Pipeline/ELABox.lean`, `Services/ABox/ABoxAbstraction.lean`, `CLI/OFNQuery.lean`):** signature-deduped `classifyCompactELWithSimpleABox` returning `CompactELHierarchy` directly, `SubClassOf(C₁, ObjectComplementOf(C₂))` normalization in `EL.lean` + `ELNormalizeSound.lean`, and `covered = true` short-circuit in `ABoxAbstraction.lean` (`hierarchyCorrect_of_covered`).

### Changed

- **Wider-datatype interval pruning and $O(\log K)$-bit rational witnesses (`WiderDataCore/Numeric.lean`, `WiderOrderCells.lean`, `WiderDataReduction/Partition.lean`):** added proved `decPartitionEmpty_sound` (`xsd:decimal`) and `floatPartitionEmpty_sound` (`xsd:float`, `xsd:double`) to `intPartitionEmpty`, eliminating $2^N$ Venn-partition blowup on ordered decimal/float facet restrictions; replaced exponential $10^{k+1}$ / $3^{k+1}$ denominators in `properDecStep` / `nonDecRatStep` with $O(K)$-sized denominators (`ore_ont_11305` solved in 1.67 s).
- **Saturation & ParallelEL performance:** detached `st.queue` via `st.takeQueue` before folding path conclusions in `Engines/Saturation/Graph.lean` (eliminating a 33% shared-array copy hotspot, >15× saturation speedup on large path-heavy ontologies); replaced $O(|S|^2)$ `directParents` scan in `ParallelEL.lean` with $O(\sum |S[\text{mid}]|)$ dominated-`HashSet` pruning (`ore_ont_3524` 12.7 s); retried clashed UNSAT pairs past the 64-step cap and sequenced large custom-data passes in `CoupledClassifier.lean`.

### Benchmarks

- **Full ORE 2015 corpus (1,920 ontologies) + 17 modern OBO releases (60 s, 16 workers):** **1,854 / 1,920 (96.56%)** ORE 2015 decided (**1,852** Lean-verified; **1,868 / 1,937** overall), up +21 from the initial full-corpus baseline (1,833), reducing the only-Konclude gap from 76 to **55**.

## v1.4.8 (2026-12-14)

### Added

- **Unconditional `owl:real` semantics transfer for all rule-free OWL 2 DL (`Semantics/OWL2/RealTransferFull.lean`):** proved `satisfiable_real_iff_all` and `entails_real_iff_all` (plus `RealAgree.universal`, `HierarchyCorrect.toReal_all`, and `materializeOntologyRuntime_sound_all`) via forward signature-preserving irrational embedding and backward countable downward Löwenheim–Skolem transfer. Closes all rule-free `real_semantics_certified` proof gaps (including `owl:real` mixed with custom datatypes, `xsd:pattern`, `rdf:langRange`, `owl:topDataProperty`, `DatatypeDefinition`, `HasKey`, and anonymous individuals) with zero runtime overhead.
- **ABox abstraction & lazy clash-guided refinement (`Semantics/OWL2/ABoxAbstraction.lean`, `Services/ABox/ABoxAbstraction.lean`, `ABoxAbstractionSound.lean`):** homomorphic pullback semantics and SWRL transfer theorems, signature-based summary partitioning with proven-coverage dedup, RL pre-refinement (`preRefineRL`), 2-hop clash expansion, and certified summary-vs-concrete sandwiches for classification, realization, and materialization (large-ABox `SROIQ(D)` materialization: 402 inds in 0.025 s, 2,002 inds in 0.155 s, 8,002 inds in 2.48 s).
- **Unrestricted certified SWRL `--classify` (`RuleClassify.lean`, `RuleClassifySound.lean`):** proved `classifyWithRulesV_unrestricted_correct` over `ruleOutputClasses` under `realDatatypeMap` and `realBuiltinSem`, wired into `CLI/OFNQuery.lean` (`classifyResolvedWithRulesV`).

### Changed

- **`realWider` and `classifyLowered`:** upgraded `Ontology.realWider` to lower `owl:topDataProperty` / `owl:bottomDataProperty` before `encodeWiderData`, simplified `classifyLowered` via `RealAgree.universal` so lowered SWRL ontologies never fall back to `O(|NC|²)` `classifyByRealDecide`, and simplified rule-free `realSemanticsField` / `withQueryRealSemantics` in `CLI/SWRLProfiles.lean`.

## v1.4.7 (2026-12-14)

### Added

- **Symbolic data variables in SWRL rules:** exact data-value model checking (`DataModelCheck.lean`) and per-instance symbolic roll-up in CEGAR (`decideWithSWRLDataCegar?`, `entailsFastDataCegar?`), certifying non-local data-variable rules (joins, two-variable comparisons, head copies, arithmetic, dense ranges, and bounded list-index rules such as `ore_ont_714` and `ore_ont_15993`) under the official semantics.
- **`owl:real` certification for complex queries and materialization:** `entails_real_iff_of_branches_wider` + branch-level `realWider` checking in `withQueryRealSemantics`; `ClosureCheck` lifted to `realDatatypeMap` and `materializeOntologyRuntime_sound` generalized from `realFree` to `RealAgree`.
- **Certified saturation via derivation logs:** moved global saturation to untrusted Layer 4 (`Engines/Saturation/Graph.lean`) emitting `SatCheck.SatStep` logs verified by `Kernel/SatCheck.lean` (`checkSatLog_sound`, `checkSatStateMatches_sound`, `checkABoxInconsistent_sound`), retiring ~7,700 lines of implementation-coupled `Kernel/SaturationSoundness/*` proofs.
- **OWL 2 RL + SWRL incremental DRed engine:** `Services/ABox/IncrementalRL.lean` (`checkRLProof_sound`, `_entails`, `_inconsistent`, `_mono`, `_retract_preserve`), wired into `sabrina-session` (`rl-incremental` mode) as a certified `ENTAILED` / `INCONSISTENT` lower bound; persisted adjacency indices and local neighbor re-derivation in `IncrementalABox.lean`.
- **Broader SWRL model patching and session witness pool:** `patchModel` closes flipped class assertions along told `SubClassOf`/`EquivalentClasses` and patches `.dataAssertion`/`.negativeDataAssertion` along told `SubDataPropertyOf`/`EquivalentDataProperties` (`FastWitness.satisfiesPatched_sound`); `entailsFastPool?` and `sabrina-session` retain up to 8 verified `FastWitness`es across queries.

### Changed

- **Classification speed (all 6/6 extended-sample timeouts solved):**
  - Tableau data-range caching (`compileCheckValue`, `@[csimp]` fast `samplePartitionFast` / `prunedExactPartitionsFast`, compiled `DataCSP` lower-bound pre-checks): 2–3× speedups on data-heavy ontologies.
  - Certified partial coupled-result handoff (`classifyCoupledOrSeed`), rebased tableau search fixes (`dataSomeClash`, per-branch GCI-split skip, `gciSplitAt`), per-role simple-role `aboxNegObj` certification, chain-aware UNSAT fallback, Priority 0.5 nominal/cardinality propagation, `ObjectOneOf` pigeonhole + `coupledRetryAltBases`, crit-only `satTransferOpen`, `dataAnteByProp`/`dataSupersMap` indexing, and large-ABox budget/deactivation caps.
  - Solved under 60 s: `ore_ont_16708` (0.31 s), `ore_ont_7668` / Wine (0.11 s), `ore_ont_14012` (26.6 s), `ore_ont_16853` (36.4 s), `ore_ont_9540` (41.6 s), and `ore_ont_9577` / COSMO (49.7 s).
- **Large-ABox coupled classification:** hoisted `ban`, `critNomRoot`, `init_s`, and `seedCritNomEdges` across budget-escalation levels in `buildCritABoxModel`, certified only the first succeeding seed in `coupledCritABoxSeeds`, and reused `sctx0` in `coupledSolveWithBase` (`ore_ont_3133` 13.86 s → 11.90 s).
- **Session and class-level SWRL query routing:** lazy `prepared` closure (`ensurePrepared`), `isOntologyInconsistentBySat` precheck, `DataCegar` session parity, fallback consistency caching, extended `tboxEntails` (`EquivalentClasses`, `DisjointClasses`, complex class expressions via `fastConsistencyCheck_exact`), and inert head-object-property rule pruning (`dropInertHeadObjPropRules_sat_iff`).

### Fixed

- **Small-ABox SWRL stalls:** lowered lazy-CEGAR and auxiliary-guard thresholds from `> 8` to `> 1` named individuals, preventing `ObjectOneOf` stalls on inconsistent small-ABox SWRL inputs (5-individual probe decides in ~4 ms, certified).
- **Non-regular role hierarchy consistency in `CLI/OFNQuery.lean`:** swapped the remaining `| [q] =>` branch to try certified engines before universal grounding.

## v1.4.6 (2026-12-12)

### Fixed

- Non-regular role hierarchies no longer hang. In the `owl2-dl-strict` profile, the regularity check fell back to an exhaustive rank search when its quick rank failed, which never finished on `counterexamples/T4`/`T5`; a strict cycle through a chain body (polynomial, `Ranked.not_strictCycle`) now refutes regularity first, and T2–T5 are rejected in milliseconds. In the default profile, consistency and query requests whose roles break the OWL 2 DL restrictions tried the exponential universal-grounding decider before the certified engines and hung on T2–T4; the engines now go first, with grounding as the fallback, and T2–T5 are refuted (`INCONSISTENT_ONTOLOGY`, certified) in about 20 ms.

### Changed

- `counterexamples/README.md` and `run_boundary_audit.py`: SABRINA is reported in both profiles, Konclude is included, and timeouts are no longer labelled as rejections.

## v1.4.5 (2026-12-12)

### Fixed

- `sabrina-session` answers (`query`, `check_consistency`, `classify`, `realize`, `explain`) now carry `real_semantics_certified` and `swrl_grounding_exact`, chosen per answer as the one-shot CLI chooses them for the active ontology. Before, only `load_tbox` reported them, and when concrete grounding was not exact (`ore_ont_714`) session answers still said `lean_verified: true`; they now say `false`, as the CLI does.

## v1.4.4 (2026-12-12)

### Fixed

- Classification, realization and materialization of ABox-heavy ontologies no longer stall. On the FPSO-BS ABox (FPEO + IOF + BFO + UO + O3PO, 7,578 axioms, 734 individuals, 4 SWRL rules), none finished in 60 s; now classify takes 14 s, realize 21 s and materialize 22 s, all certified, and the hierarchy and individual types match Konclude exactly. Two causes:
  - Every irreflexive or `Self` role edge into a named individual was rejected by the coupled search and its local-model checker, so the critical-ABox model clashed and classification fell back to the per-class tableau. Such an edge only matters when both ends are the same nominal element (`SatClosed.nomEdgeNoChar`); the checker now accepts it when the ends are local nodes with different canonical nominals, or the source has none, with `checkLocalModel_sound` re-proved.
  - Realization and materialization, which start from a verified model, skipped the coupled classifier and went straight to the per-class tableau. They now try it first (`classifyOntologyFastWithModelRuntime_correct` updated); the materializer doesn't run it twice.

### Changed

- The critical-ABox model search starts at about 24 search steps per root instead of a fixed `budget/64`, and the seed and fallback attempts share one certification context (FPSO-BS classify 19.8 s → 13.9 s, realize 30.7 s → 21 s, materialize 28 s → 22 s).

## v1.4.3 (2026-12-12)

### Fixed

- RDF input with several `owl:Ontology` headers in one graph (every owlready2 world holds `http://anonymous`) was rejected. Headers are now merged as the OWL API does: the first in document order names the ontology, every header's imports are kept, and their annotations are dropped. Streaming RDF/XML falls back to the graph mapper for such documents.

## v1.4.2 (2026-12-12)

### Changed

- Executables are about 5× smaller: `sabrina-query` 145 MB → 28 MB (100 MB → 22 MB stripped, as released). Lake's generated `main` calls `lean_initialize`, which references `initialize_Lean` and so links all of `libLean`, although the executables import only `Lean.Data.Json` (leanprover/lean4#5274). The root lakefile aliases it to the runtime-only initializer (`-Wl,--defsym=lean_initialize=lean_initialize_runtime_module`); every imported module is still initialized by its own init chain. Outputs are byte-identical to the previous build on the 56-case classify/materialize A/B, the 33-query suite and a session script; W3C 44/44, regression gate 15/15.

## v1.4.1 (2026-12-12)

Lean 4.36.0, the last Konclude-solvable base-corpus failures closed, selectable DL and SWRL profiles, and fast DL-safe SWRL entailment for agent workloads with a cached and patched verified model. `realDatatypeMap` (OWL 2 with `owl:real`) is now the official semantics, and the runtime services have end-to-end theorems under it: consistency checking and explanations on every input; classification, consistency, realization and named queries wherever the two datatype maps agree; materialization on real-free inputs; and the SWRL fast check, query answering and restricted classification on certified rule inputs. Of the 1428 benchmark files under 5 MB, 1425 are fully certified. ROADMAP *Open gaps in the guarantee* lists what is left.

### Added

- Selectable semantics (`2d37f07`): `--dl-profile` (`owl2-dl`, `owl2-dl-strict`; `--strict-owl2dl` is an alias) and `--swrl-profile` (`dl-safe`, `bounded-successor`, `swrltab`), echoed in every response. `Semantics/Rules/SWRLTab` gives a stratified semantics for `abox:hasClass`, `tbox:isSubClassOf` and `tbox:isOWLClass`; `Services/Rules/SWRLTabExpand.expandRule_iff` proves the expansion into DL-safe rules exact given a correct subsumption table. Built-ins without semantics in the selected profile are rejected by name.
- SQWRL queries are dropped before reasoning and counted in `ignored_sqwrl_queries` (`4dd7377`); `ore_ont_3726`, `ore_ont_7278` and `ore_ont_15753` now classify.
- Session and query fast paths for rule ontologies:
  - `runQuery` decides the entailment reduction with the fast SWRL check before the classification pipeline (`entailsBySWRLFast?`, `a96d4da`); asserted-fact queries on FPSO-BS went from >200 s to 3–6 s.
  - `sabrina-session` caches the prepared closure and the consistency verdict (`a96d4da`): on FPSO-BS load 0.8 s, first consistency 1.8 s then 0 s.
  - The fast check returns its verified CEGAR model (`SWRL.FastWitness`, `76d01f2`), cached by the session and reused by one-shot queries. `FastWitness.satisfies` re-runs `checkModel` with the query or its negation (61 ms on FPSO-BS) to decide one side without search (`5c20b24`); `satisfiesPatched` flips the query's fact (closed under the role hierarchy) and re-checks only the rules mentioning a changed name (`de428b1`). Session queries: `INDEPENDENT` 0.2 s when the flip checks, `REFUTED` 0.9 s, `ENTAILED` 0.5–1.2 s.
  - Class-level queries use a witness assertion (`not_entailsWithRules_of_witnessAssertion`); refuted and independent ones take ~5 s.
  - Named subsumptions are decided by restricted classification, with the engines first on large data ontologies (`0a9fa8b`); rule-ontology consistency falls back to rule-aware classification when the fast check cannot decide (`4c523cf`); queries, consistency and rule services use the complete engines, and bounded-successor applies in every command (`64840ed`).
- Lenient OWL 2 DL: role-restriction violations are decided by the certified engines; `owl2-dl-strict` rejects them (`4004d5d`).
- Proofs (`cfcc97f`): `findViolatedGroundRules_sound` (no violated ground instance ⇒ every DL-safe rule holds in the model, for any built-in semantics), `satisfiableWithRules_of_checkModel`, `FastWitness.satisfies_sound`, `FastWitness.satisfiesPatched_sound` (rules mentioning no changed name evaluate identically in the patched model), `checkModel_models`, `unfoldOntology_satisfies_bwd` and `normalizeWithDefs_satisfies_bwd`; all added to the headline axiom audit.
- Official semantics: `realDatatypeMap`, the OWL 2 datatype map with every real number in `owl:real`. On a *real-free* input, every `datatypeMap` answer is exact under it. Real-free means no `owl:real` atom, `owl:topDataProperty` only as a superproperty, no datatype definition, and only DL-safe rules without built-ins or data variables (`Ontology.realFree`, `SWRL.rulesRealFree`).
  - Theorems: `satisfiable_real_iff` and `entails_real_iff` (`Semantics/OWL2/RealTransfer.lean`); `SWRL.satisfiableWithRules_real_iff` and `SWRL.entailsWithRules_real_iff`, for any built-in semantics on either side; `HierarchyCorrect.toReal`, with `classifyCoupled_real`, `classifyEnhancedStd_real`, `classifyExact_real` and `classifyPureSaturation_real`.
  - Proof: models of either map convert to models of the other with the same objects. Fresh data elements (irrational cuts, or irrational witnesses) are added only to `owl:real`, and no data property takes them as values (`DataSim`).
  - Also: `normalizeWithDefs_satisfiable_iff_models` and `normalizeWithDefs_entails_subClass_iff_models` relate a normalized problem's models to the source ontology for any datatype map.
  - Runtime: every `sabrina-query` response after parsing, and the session's `load_tbox` and status responses, carry `real_semantics_certified`. `sabrina-dev realfree` lists the axioms that fail the check.
  - Cost of the check: 0–1 ms on FPSO-BS, `ore_ont_10425` and `qudt-owl`; 9 ms on 344k axioms. With the extensions below, 1427 of the 1428 benchmark files under 5 MB pass, FPSO-BS among them; 1425 once grounding exactness is required (`ore_ont_714`, `ore_ont_15993`).
- `fastConsistencyCheck` is exact under the official semantics on every input (`fastConsistencyCheck_exact`), with no real-free or encoding hypothesis: the guard the tableau already runs (`needsExactDataSolverFirst`) gives the agreement of `datatypeMap` and `realDatatypeMap` on the problem it answers (`sat_real_iff_of_guard`, with the problem-level transfer `sat_real_iff_of_noReal`). No runtime change. Explanations are now exact on every rule-free input, `owl:real` included, and `--explain` reports `real_semantics_certified: true` there.
- Rule-free entailment queries answered by the exact query engines report `real_semantics_certified: true` on every input, from the engine's own theorem (`classifyExtendedQuery_fast_exact`, `decideRealExtendedQuery_sound`, `decideRealSourceQuery_sound`), rather than from the up-front real-free check.
- The classification pipeline, the tableau fallback, consistency and the realizer are proved exact under the official semantics wherever the two datatype maps agree on named queries (`RealAgree`), not only on real-free ontologies; the wider data encoding gives that agreement (`RealAgree.of_wider`). This backs `real_semantics_certified: true` for consistency, classification, realization and named queries on rule-free ontologies with `owl:real` atoms whose encoding succeeds (`ore_ont_9240`), which the runtime reported before without a full theorem. Materialization keeps the real-free condition.
- Fast entailed named subsumptions with rules: a named subsumption the TBox alone entails is answered from its ⊥-module by the restricted classifier before any rule-aware check (`SWRL.tboxEntails`, proved sound with any rules and ABox by `tboxEntails_sound`); on FPSO-BS `ThreePhaseSeparator ⊑ GasLiquidSeparator` went from over 200 s to 0.02 s in the session (3.4 s one-shot, with loading and consistency). The witness assertion for class-level queries now also concludes `ENTAILED` when it has no model and the witness role is fresh (`satWithRules_witnessAssertion_of_existsWitness`, `entailsWithRules_of_witnessAssertion_unsat`). The fast entailment path no longer runs the negated-query check when the witness branch applies (it was computed eagerly).
- Rule-aware restricted classification proved (`classifyWithRulesV_correct`, `Services/Rules/SWRLReduction/RuleClassifySound.lean`): named-subsumption queries, consistency and the entailment queries built on them (`entailsWithRulesClassify_sound`) are exact under the official semantics on certified inputs. The classifier moved from the CLI into `Services/Rules/SWRLReduction/RuleClassify.lean`, written as plain functions with the same outputs. Runtime changes, restricted classification only: a certified lowering with `owl:real` atoms (from built-in comparisons) goes to the exact `owl:real` tableau (`classifyByRealDecide`), the guard class must be fresh from the queried classes, and the CEGAR loop classifies only real-free ontologies. Model shortcuts in the CEGAR checks now skip `owl:Thing` and `owl:Nothing` (a probe decides them). When a check fails, restricted classification reruns without the checks and its answer is reported unverified (`lean_verified: false` on the consistency-reduction query route and the rule-aware consistency fallback), so no input loses its answer. Unrestricted `--classify` outputs are unchanged.
- SWRL query answering proved (`entailsFast_sound`, `Services/Rules/SWRLReduction/FastQuery.lean`): on inputs with `real_semantics_certified`, every verdict of the fast entailment path (one-shot and session queries, with the cached model and the witness assertion for class-level queries) is exact under the official semantics. The routing moved from `entailsBySWRLFast?` into `SWRL.entailsFast?`. New runtime checks: a query checked by a new search must keep `swrl_grounding_exact` and name only known individuals, and one checked on the cached model must not touch a concrete-grounding source property; otherwise the full pipeline decides. 10 of 10 test queries keep their verdicts and routes.
- SWRL fast check proved (`decideWithSWRLFastWitness_sound`, `Services/Rules/SWRLReduction/FastCheckSound.lean`): on inputs with `real_semantics_certified`, every answer decides satisfiability with the rules under the official semantics. New: `encodeGroundRuleSmart_sound`, `cegarLoop_sound`, `staticPass_iff`, `groundAllRulesWithGuard_oneOf_iff`. The static loop and the CEGAR loop became recursive functions (`staticPass`, `cegarLoop`) with the same outputs. On certified inputs the `datatypeMap` steps run only on real-free ontologies (else the CEGAR loop hands over to the fallback, and `fastConsistencyCheck` to `decideRealOntology?`), and the fallback's guard class is checked fresh; neither fires on the corpus.
- Concrete SWRL grounding proved complete under `swrl_grounding_exact` (`groundConcreteRules_complete`, `concreteGrounding_sat_iff`): grounding preserves satisfiability exactly under the official semantics. The check now also requires that `owl:topDataProperty` is not a source property, that literals in axioms on a source property decode, and that rule class atoms have no `DataHasValue` on a source property; no corpus file changes.
- Concrete SWRL grounding proved sound (`groundConcreteRules_sound`): its axioms hold in every model of the rules under the official semantics. Built-in propagation, the concrete rule grounding and its rounds were rewritten as recursive functions with the same outputs (54 of 54 classify/materialize outputs identical on the rule corpus).
- Realization and materialization proved: `realizeFromHierarchyWithModelRuntime_correct` (`Strategy/Pipeline/RealizeSound.lean`), wherever the two datatype maps agree (`RealAgree`), and `materializeOntologyRuntime_sound` (`Services/ABox/MaterializeSound.lean`) on real-free ontologies. The positive ABox closure now writes a derivation log; `checkClosureLog` replays it and keeps only facts whose justification checks (`checkClosureLog_sound`). Realization and property extraction use the kept facts only. The realizer, ego-neighborhood index and property extraction were split into named functions with the same outputs. One behavior change: a `SubObjectPropertyOf` found by refutation on the TBox module is now confirmed by `decidesAxiomEntails` on that module before it is output.
- Fast classification pipeline proved (`Strategy/Pipeline/FastRuntimeSound.lean`): `classifyOntologyFastWithModelRuntime_correct`, `classifyOntologyFastRuntime_correct` and `consistencyFastRuntime_correct` give exact answers under `realDatatypeMap` wherever the two datatype maps agree (`RealAgree`). New engine theorems: `analyzeSaturation_sound` (pure hierarchy and seeds), `HornCB.classifyHornCB_sound_complete` (every datatype map), `normalizeEL_entails_sub_iff`, `proposeVerifiedModel_modelOf`. `normalizeEL` takes the output classes and rejects an auxiliary name equal to one (never seen in practice); `classifyHornCB`, `analyzeSaturation` and the pipeline fallback were split into named functions with the same outputs.
- Tableau fallback proved (`Strategy/Pipeline/FallbackSound.lean`): `classifyTableauFallback_correct` gives `HierarchyCorrect realDatatypeMap` wherever the two datatype maps agree, assuming the initial model is a model (`ModelOf`) and the saturation seed is valid (`SatSeedValid`); `classifyTableauFallback_correct_plain` and `classifyLoweredRulesRuntime_correct` need neither.
- Runtime explanations proved: `explainInconsistencyRuntime_sound` and `explainEntailmentRuntime_sound` give the verdict and minimal justifications under `realDatatypeMap` on every rule-free input, `owl:real` included. New `_on` forms of the justification theorems (`findOneUnsatJustificationWith_sound_on`, `findAllJustificationsParWith_sound_on`, …) and `decidesAxiomEntails_iff_on` take an oracle exact only on the ontologies it is called on; the old forms follow. `negateQueryBranches_realFree`: negating a real-free query gives real-free branches.
- `owl:real` atoms under the official semantics: a rule-free ontology whose normalized problem has a wider data encoding (`Ontology.realWider`) has the same consistency, named subsumptions and named class assertions under both datatype maps (`WiderData.satisfiable_real_iff_wider`, `entails_subClass_real_iff_wider`, `entails_classAssertion_real_iff_wider`). `RealAgree.of_wider` turns this into the agreement the pipeline theorems take, so consistency, classification, realization and named entailment queries are certified from it when the real-free checks fail; materialization and the session keep the real-free condition. Benchmark files under 5 MB with the flag: 1427 of 1428 (`ore_ont_9240` added). `sabrina-dev realfree` reports `real_wider`, `wider_ms` and `wider_certified`.
- Built-ins under the official semantics: `realBuiltinSem` is the official built-in semantics. Rules with built-ins are covered when built-ins occur only in bodies and every data variable is bound by a body data property atom or as the output of a functional built-in (or `swrlb:equal`) with bound inputs (`SWRL.rulesRealSafeBuiltins`). New `SWRL.satisfiableWithRules_real_iff_builtins` and `entailsWithRules_real_iff_builtins` (`datatypeMap` with `stdBuiltinSem` ↔ `realDatatypeMap` with `realBuiltinSem`), from `realBuiltinSem_pull` / `stdBuiltinSem_pull` (the two agree on values of some datatype) and `realBuiltinSem_output` / `stdBuiltinSem_output`. `Interpretation.ofReal` gives fresh data to every value outside all value spaces, not only to irrational witnesses. The rule simulation is now one-directional (`satisfiesDLSafeRule_transfer`). Benchmark files under 5 MB with the flag: 1426 of 1428 (`ore_ont_13129`, `15753`, `15993`, `714` added; `3726` and `7278` were miscounted before, since `sabrina-dev realfree` did not drop SQWRL queries as the runtime does). `sabrina-dev realfree` now drops them and reports `rules_real_safe_builtins` and `certified`.
- Data-safe rules under the official semantics: rules with data variables are covered when every data variable is bound by a body data property atom other than `owl:topDataProperty` and the rule has no built-in (`SWRL.rulesRealSafe`). `SWRL.satisfiableWithRules_real_iff` / `entailsWithRules_real_iff` now take this condition, which real-free rules meet (`rulesRealSafe_of_realFree`). No extra corpus file is certified: the 7 remaining rule files all use built-ins. `sabrina-dev realfree` also reports `rules_real_safe`.
- Datatype definitions under the official semantics: without rules, an ontology that is real-free after unfolding its datatype definitions is covered (`Ontology.realFreeUnfolded`, `Ontology.queryRealFree`; `satisfiable_real_iff'`, `entails_real_iff'`, `HierarchyCorrect.toReal'`). New `unfoldOntology_entails_iff_with`: entailment is preserved by unfolding, under any datatype map; `unfoldAxiom_fwd_iff` / `unfoldAxiom_bwd_iff` are now generic. The classifier corollaries, `fastConsistencyCheck_sound` and the runtime classifier/realizer theorems take the wider condition. Benchmark files under 5 MB with the flag: 1419 → 1420 of 1428 (`ore_ont_15682`); the check costs ≤ 4 ms per file and runs only when `realFree` fails. `sabrina-dev realfree` also reports `real_free_unfolded`.
- `fastConsistencyCheck` branch theorems, on which `fastConsistencyCheck_exact` rests:
  - tableau (`tableauBranch_sound`, `685b27c`);
  - EL++ under any datatype map (`elBranch_sound`, from `ELModel.toInterpretationWith`, `decideELConsistency_sound_with` (`0539f62`) and `normalizeEL_sat_iff`);
  - counter problem (`counterBranch_sound`, `normalizeWithDefs_witness_sat_iff`, `d1b0a22`);
  - `decideRealOntology?`.
  
  `SolvesQueriesOf` relativizes `classifyOntologyWith_sound_complete` / `realizeOntologyWith_sound_complete` to the ontologies actually queried, giving `classifyOntologyRuntime_sound_complete` and `realizeOntologyRuntime_sound_complete`.
- `normalizeEL_sat_iff` (`Calculi/Saturation/ELNormalizeSound.lean`, `17689e6`): `normalizeEL o = some axs` implies the normalized axioms are satisfiable exactly when `o` is, under any datatype map. `NormState` records each auxiliary's source subexpression (`clsDefs`) and role path (`roleDefs`). `normalizeEL` now checks that auxiliary names are distinct and absent from the input (`auxNamesFresh`): 7–12 ms on uberon-base, hp-base and mondo-base, 81 ms on go-plus (283k axioms), about the cost of the normalization fold; it held on all of them. `sabrina-dev elnorm` reports both times.
- Kernel-verified inert head-object-property rule elimination (`dropInertHeadObjPropRules`) and custom/uninterpreted datatype sandwich (`CustomDatatypeSandwich.lean`) (`f8f2737`).
- `scripts/regression_gate.py`: 15 structural canaries with wall-time and RSS budgets (`cff7d3c`).

### Changed

- Lean 4.35.0 → 4.36.0 (`b92a98d`). `withPtrEqDecEq` takes `withPtrEq` explicitly; the polymorphic `sameList` in `Search/Transitions.lean` became a call-site macro, since 4.36 refuses `withPtrEq` at a type variable. Classification and query times are unchanged within noise.
- `classifyTableauFallback` split into named steps (`collectToldSups` as folds over `addToldAxiom` and `toldClosure`, `harvestByWorld` / `harvestWorld`, `fallbackRow`, `checkCands`, `fallbackAssemble`) so they can be proved. One guard was added: a model never refutes `owl:Thing` as a subsumer, which it already never did since `owl:Thing` is always a told subsumer. Same outputs as before on 23 ORE files (12 with rules, `ore_ont_15753` through the fallback); regression gate 15/15, W3C 42/42.
- `findViolatedGroundRules` rewritten as small recursive functions (`groundBodyStatus`, `groundHeadStatus`, `checkGroundRule`, `scanInstances`, `scanRules`) with identical results and batching; the 90-query FPSO-BS replay matches every verdict.
- Performance (`09f737e`–`2f2235f`): role-chain saturation and path facts, coupled certification, SAT search and UNSAT proving on large role-chain ontologies; `SharedModel` and `SatState` hot loops without array/HashSet cloning, bit-packed `visFlat`, flattened Step 6b/9 local-witness sets with dead-end fast paths; ParallelEL normalization dedup (`ore_ont_14607` OOM → 1.87 s); O(N) wider-data encoding and HashSet-indexed DataCSP (`ore_ont_10425` 60 s → 4.2 s); critical-ABox label queue fixes (`ore_ont_3077` 60 s → 21.7 s).
- Coupled classifier: Priority 4 `unsupTBox` closure and a fast ABox refutation probe guarded to isolated ABoxes (`c4c1133`, `44b4ac7`), proving `ore_ont_1123` inconsistent in ~11 s (Konclude times out); `hubSatNodes` restricted to slice-hub ontologies (`553bfe3`).

### Fixed

- Concrete SWRL grounding (rules with data variables and built-ins) tries only candidate literals, which misses values forced by data restrictions: an inconsistent ontology could be reported consistent and verified. Answers now carry `swrl_grounding_exact`. When `SWRL.concreteGroundingExact` fails (sources not closed, `SWRL.concreteDataClosed`, or a temporal built-in, which `realBuiltinSem` does not define), `lean_verified` and `real_semantics_certified` are false. `ore_ont_714` and `ore_ont_15993` are no longer certified. New W3C gate cases `SWRL-001` and `SWRL-002`.
- All Konclude-solvable failures on the 392-ontology base corpus (`ore_ont_14607`, `ore_ont_10425`, `ore_ont_15063`, `ore_ont_3077`, `qudt-owl`) (`f8f2737`): 389/392 verified. Extended ORE sample: 681/692 (292/300 unseen).
- 12 ORE regressions, with size-free guards (`cff7d3c`).
- Responses from the grounding and exact-query helpers of `sabrina-query` (`decision_basis` `universal-grounding`, `ranked-role-bounds`, `sroiqd-real-query`, `sroiqd-exact-query`) lacked the profile fields, `real_semantics_certified` among them; they now carry them.
- Lean 4.36's `grind` produced an ill-typed proof term in `Termination/Unraveling.lean` (the kernel rejected it); replaced by an explicit case split.

### Known gaps

See ROADMAP *Open gaps in the guarantee*: materialization and some query routes with `owl:real` atoms, rules beyond the certified fragment, and unrestricted `--classify` on rule ontologies.

## v1.4.0 (2026-12-06)

Layered modular architecture, complete retirement of the legacy v1 pair pipeline, major coupled-classifier gap closure across ORE 2015, and contention-free parallel scaling with 8-way parallel saturation/context certification. Every answer remains proved or checked in Lean 4 with zero `sorry` and strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Changed

- Layered source layout (ROADMAP W.1, W.3). Sources live in `Observability/`, `Logics/`, `Semantics/`, `Frontend/`, `Calculi/` (proved saturation and tableau calculi), `Kernel/` (certificate checkers), `Engines/` (certified, untrusted search), `Procedures/`, `Strategy/`, `Services/` and `CLI/`, with no upward import anywhere. ARCHITECTURE.md maps old module paths to new ones.
- Modularized all large (>3k-line) modules into focused submodules (Tier 1: `SaturationSoundness`, `SaturationCompleteness`, `LocalModelCheck`, `Engines/Coupled/Search`; Tier 2: 10 remaining large modules split into 35 focused submodules) with thin re-export facades and zero API or trust-boundary changes.
- Technique-based names (ROADMAP W.6). Modules, namespaces and declarations are named after what they implement rather than roadmap stages: V5 → `Coupled` (`classifyCoupled`, `CoupledParams`, `Engines/Coupled`, `CoupledClassifier`, `CoupledMaterialize`; Kernel files `LocalModelCheck`, `RefutationCheck`, `SaturationGraft`), `FastCB` → `HornCB`, `FastEL` → `ParallelEL`, `FastClassification` → `Classifiers`, `FastLocality` → `ModuleExtraction`. Library users must update `import`, `open` and declaration names; the CLI and its JSON output are unchanged.
- Shared types and lemmas moved down a layer: `Semantics/OWL2/ClassHierarchy`, `Semantics/OWL2/QueryEntailment`, `Semantics/Data/Datatypes/XMLLiteral`; tableau theorems over source ontologies moved to `Calculi/Tableau/SROIQD/OntologyQueries`; strict OWL 2 DL validation moved to `Procedures/Validation/`.
- Parallel scaling & certification (`SatState.lean`, `LocalModelCheck/`, `SaturationCompleteness/`, `CoupledClassifier.lean`):
  - Extracted `propagateOneLabel`/`propagateQueue` out of `SatState.propagate` and lifted helper closures in `LocalModelCheck.Checker`, eliminating the 56-slot per-iteration closure and MT atomic refcount contention across workers.
  - Wired 8-way `parAllRangeC`/`parAllHashMap`/`parAllHashSet` and `@[inline]` step helpers across saturation/context certifiers; added `certifySatClosedWithVis` so `certLocalCertCtx` reuses `ctx`'s precomputed `posSet`, `affSet`, `RoleAuto`, nominal table, and `visByPair` without rebuilding or double-checking `visOk`.
  - Replaced O(n²) `Array.contains` scans on `diffIndIds`, `unsupTBox`, `chainExistTriples`, and `dataAnte` with verified O(1) hash-set lookups; short-circuited `hasPosNomArr` when `tightList` is empty; reused `sctxBase` as `sctxUnsat` on the base path and gated `stackPre?` on `searchClasses ≥ 512`.
  - Benchmarks (8C/16T): `foodon.owl` (w=16) 10.28 s / 62.64 s CPU → **7.65 s / 27.94 s CPU** (-55% CPU, 5.52× `stack_par` scaling); `ore_ont_2313.ofn` (w=16) 11.76 s → **1.98 s** (5.94×); `ore_ont_2678.ofn` 7.97 s → **5.64 s**; `mondo-base.owl` **7.57 s** (53 ms per-class).

### Removed

- Legacy v1 pair pipeline (`Engines/CompletionGraph/` and the pair-queue machinery in `Strategy/Pipeline/Runtime.lean`), replaced by an exact per-class SROIQ(D) tableau fallback for inputs outside the coupled fragment.
- Extracted `logic-core` package removed from `sabrina-reasoner`.
- Dead code with no caller: the switched-off global completion graph (`useGlobalCompletionGraph`, `CompletionCache.restrict`, `checkCBCanonicalModel_subset`; the `sabrina-global-graph` profile line, which always printed `built=false`, is gone), `Transitions.lean` (commented out since 2026-11-29; it depended on tableau internals that no longer exist), and the standalone ALCH and role-chain checkers superseded by the SROIQ(D) tableau (`Logics/ALCH/Query`, `Logics/ALCH/Reduction`, `Logics/RoleChains/Search`).

### Fixed

- Closed coupled-classifier gaps across ORE 2015 (`ore_ont_10109` left-hand data cardinalities, nominal-heavy critical-ABox convergence, `ore_ont_1478` per-class budget, large `unsupTBox` and role-absorbed per-class search, kernel nominal/all closure): 10 previously timing-out ORE 2015 ontologies (`4961`, `6272`, `11477`, `14334`, `15682`, `1397`, `1478`, `6333`, `15344`, `10109`) now solve on `pipeline.coupled`.

- The closure certifier `certifySatClosed` accepts predecessor witnessing (`∃r.C` met by the parent, e.g. under an inverse-functional role), as the `SatClosed` specification always allowed. A node is used as the root of the unravelling only if it passes the new per-node check `rootOkB`: classes decided by the base saturation, the consistency witness, and graft targets in `checkLocalModel` (which also requires such nodes to keep an active parent and receive no local edge). The plain saturation paths use `certifySatClosedStrict`, which behaves as the old certifier. `ore_ont_6934` now classifies on the coupled path (1.9 s, previously the v1 fallback); `ore_ont_1478` gets a certified critical-ABox base but still times out in the per-class search.
- The sub-graph cache warm-up counts failed attempts and is capped at 8 nodes per class left to the per-class search. On the 392-ontology benchmark, verdicts and answers are unchanged, 20 inputs are 1.5 to 5× faster and total time fell from 1462 s to 1368 s.
- `TextbookSRIQABoxAdmissionExamples.lean` compiles again. Its two `decide` proofs stopped reducing after the decision procedures moved to well-founded recursion; those two facts are now evaluated `#guard` checks, and the two theorems derived from them were dropped. The rest are proofs again.

- `--materialize` honours `--workers` when the coupled materializer cannot answer; the runtime fallback was fixed at 8 workers. The output does not depend on the worker count.

### Added

- `ARCHITECTURE.md`: the layers, the import rules and the certificate/checker interface.
- Strategy record (ROADMAP W.2): `Sabrina.Strategy` and `CoupledParams` gather every engine choice and search parameter (budgets, node caps, escalation levels, seeds, worker granularity, thresholds). Defaults equal the previous constants, and default output is unchanged. New CLI flags `--strategy <preset>` (`default`, `horn-only`, `saturation-only`, `coupled-only`, `tableau-only`) and `--budget key=value,...`; JSON classify and materialize requests take a `"strategy"` object. The exact tableau always remains the complete fallback, so a strategy changes speed, never answers. `classifyCoupled` and its soundness, completeness and worker-invariance theorems hold for every `CoupledParams`.
- Structured tracing (ROADMAP W.4): `--trace` prints JSON-line stage events on stderr (`read`, `parse`, each pipeline engine attempt, every stage of the coupled classifier with timings and counts, materialization and rendering). `Observability/Trace.lean` is the only place that prints diagnostics, and `--profile-pairs` output is unchanged. The pipeline runs `classifyCoupledTraced`, proved equal to the certified `classifyCoupled` by `rfl`.
- `sabrina-dev` executable: `stages`, `materialize`, `saturation`, `critical` and `class` (the coupled search for one class at escalating budgets), `certify` (which closure checks reject the base saturation) and `critabox` (critical-ABox model candidates, why their grafts fail, and the per-class search on the grafted base).
- `scripts/check_layers.py` (CI): rejects every upward import between layers.
- `scripts/check_trust.py` (CI): fails if any headline or Kernel theorem's proof uses a lemma about the untrusted search (`Engines/Coupled`), or if a Kernel theorem's full closure reaches `Engines/` or a higher layer. It found that the coupled procedures relied on a grafting lemma in the untrusted search; the graft moved to `Kernel/SaturationGraft.lean`.

## v1.3.0 (2026-12-04)

Architecture v2: one certified global saturation plus the V5 tableau for critical classes, taking over from the per-class SROIQ tableau as the main path for expressive classification (the tableau remains a fallback). Every answer is checked by machinery proved sound and complete in Lean (only `propext`, `Classical.choice`, `Quot.sound`).

- Saturation (V1–V4): interned core representation; global saturation with individuals, data properties, role characteristics and per-role regular-chain automata; soundness (V3a) and completeness via the unravelling lemma (V3b), with a self-verifying closure certifier (`certifySatClosed`).
- V5 tableau for critical classes: certified local models, certified UNSAT refutations, shared multi-root models, critical-individual ABox models, predecessor witnessing. `foodon.owl` 8.4 s, `uberon-base.owl` 3.5 s, `chebi-lite.owl` 11.4 s and `mondo-base.owl` 11.8 s (both previously timed out), `sio.owl` 2.3 s.
- Materialization: `V5Materialize` reduces types, sameAs, sub-properties and property assertions to one certified `classifyV5` call, proved sound and complete; `--materialize` uses it without SWRL rules (`ore_ont_15184` 23.9 → 8.4 s, `ore_ont_7474` 28.6 → 16.0 s). New `--types-only` flag.
- Also: streaming RDF/XML parser (8–14× faster parsing), FastEL hot-path work, lazy CEGAR for high-arity SWRL rules, SWRL inconsistency fast path.

### Added

- V5 critical-individual support, and `--materialize` routed through `V5Materialize`. Without SWRL rules, the certified V5 materializer answers first; anything outside its fragment falls back to `materializeOntologyRuntime`.
  - Search (untrusted; every answer is still certified):
    - `buildCritABoxModel` completes the critical ABox in rounds. Each critical nominal node becomes a root. Active predecessors and nominal users are banned from grafting (`graftBan`). Active nominal nodes whose copies gain labels join the roots. The result is grafted with `nomOverrides`/`nomDeact` and certified by `certLocalCertCtx` (`v5CritABoxBase`, `v5CertifyABoxGraft`).
    - Critical nominal roots no longer cause a false clash (`critNomRoot`). Strategy N witnesses `∃r.{b}` by the root of `b`.
    - `proveUnsatV5` expands ABox edges for each nominal it meets. It logs the new proof steps `introNom` and `aboxObj`, which the existing `checkIntRefute` already proves sound.
  - Data, with proofs:
    - `dataImplies` refutes `∃dp.{l}` from a bound `{l'}` that denotes a different value. This uses `solveDataCSP_edge_origin_range`: every solution edge's value lies in its lower bound's range.
    - `SatClosed.dataAnteClosed` gains a second alternative, `dataSolRefutes`: the node's data-CSP solution has no `dp` edge to the value of `l`. It is checked by `certData` and `checkLocalModel`, and used in the unravelling truth lemma and the graft lemma.
  - Search speed: `propagate` re-solves only the data CSPs of nodes whose data labels changed. It also keeps chain-relevant labels (`chainLabs`) and per-node obligation labels (`oblList`), so steps 8–9 and priorities 1–3 no longer rescan every label.
  - Results:
    - `--materialize --inferred-only --workers 16`: `ore_ont_15184` 23.9 → 8.4 s and `ore_ont_7474` 28.6 → 16.0 s. Output is identical to the runtime engine, except that asserted `EquivalentClasses` written in a different member order are no longer repeated (112 / 113 axioms).
    - The SWEET V5 extensions classify: `k_data` gave a false verdict, now 5.7 s; the full 15184 extension gave a false verdict after 57 s, now 13.7 s.
    - Controls unchanged or faster: `foodon.owl` 7.2 s, `uberon-base.owl` 3.5 s, `ore_ont_7409.ofn` 16.3 s, `mondo-base.owl` 9.2 s, `sio.owl` 2.3 s.
- `ABox/V5Materialize.lean` (new; `ABox/Materialize.lean` unchanged): materialization reduced to one `classifyV5` call. Fresh classes `urn:sabrina:v5mat:k` encode the queries: `N_a ≡ {a}` (types, `N_a ⊑ C`; sameAs, `N_a ⊑ N_b`), `P_r ≡ ∃r.A` (sub-properties, `P_r ⊑ P_s`), and lower bounds `∃r.N_b ⊑ E` / `∃dp.{l} ⊑ V` (property assertions, `N_a ⊑ E`). `withDefs` reinterprets every fresh name by its semantic expression, so the extension is conservative (`axiomHolds_withDefs`). Per-query equivalences: `entails_type_iff`, `entails_same_iff`, `entails_subprop_iff`, `entails_objAssert_iff`, `entails_dataAssert_iff`. `v5MatCore_sound_complete`: inconsistency is exact, and the subsumptions, unsatisfiable classes, types, sameAs, and sub-properties are each sound and complete. Property assertions are sound and complete relative to an untrusted told-closure candidate set (`objCandidates`, `dataCandidates`). `v5MaterializeWith_spec` gives the `materializeWith_entailed` shape: inferred axioms are entailed and anonymous-free, `includeAsserted` preserves models, and every axiom of a requested category is asserted or inferred. Without property assertions, `ore_ont_15184` / `ore_ont_7474` take 1.1–1.2 s, against 23.9 s for the runtime materializer. The outputs are identical (SubClassOf 941, ClassAssertion 345, SubObjectPropertyOf 549), except for asserted EquivalentClasses / SameIndividual, which V5Materialize does not repeat. Not wired into the CLI yet: with property-assertion candidates on SWEET, the lower bounds make the individuals' nominal nodes critical. `classifyV5` then stalls in `proveUnsatV5` after the false critical-nominal clash in `searchSatV5`. The critical-ABox stacked model fails `certLocalCertCtx` because a role-chain automaton reaches nominal saturation nodes in `buildSharedLocalModel`.
- `certifySatClosed`: hashed, proved membership indices replace linear scans (`mapArrSet` / `mapArrSet_sound` for the positive-subterm maps in `certTBox`; `arrArrSet` / `arrHas_sound` for the incoming-edge check in `certEdges`). Hub nodes with ~10⁵ incoming edges made these quadratic. `chebi-lite.owl` now classifies in 11.4 s (5,311,149 subsumptions, 315,760 direct-parent edges, identical to Konclude's 315,760; Konclude 13.2 s); `mondo-base.owl` in 11.8 s (433,296 subsumptions; Konclude segfaults). Both previously timed out.
- Saturation speedups with identical results (critical sets bit-identical on 10 controls): `allWeakenAdds` memoises candidate labels per filler node and pre-checks roles (ore_ont_6712 saturation 21.0 → 4.5 s), and the nonlocal-universal criticality check explores only the forward cone of sparse roots before falling back to the whole-graph backward search. End to end: ore_ont_6712 29.8 → 14.9 s, ore_ont_9739 9.4 → 4.2 s, ore_ont_4242 5.6 → 2.6 s, ore_ont_2415 5.9 → 2.7 s.
- RDF mapping (lax mode): a declared object property used with a literal, or a declared data property used with an IRI, is read as the other kind of assertion on the same IRI, as the OWL API does (sound: object and data property names are interpreted separately; strict mode still rejects it under §5.8.2). QUDT now parses.
- foodon.owl 25.1 → 8.4 s (`lean_verified`, same 579,583 subsumptions): `∀`-weakening in the saturation (`allWeakenRounds` with `allWeakenOk_sound` / `allWeakenPush_sound` / `allWeakenRounds_sound`), keyed `certTBoxAnte` (`conjKey_refuted`), certified-dual `conjRefutedLocalD` in `checkLocalModel`, `v5Par2` overlap of base/stacked certification with shared-model building and the per-class phase, a joint-negation search per class, and leaner `buildSharedLocalModel` loops. Also `uberon-base.owl` 6.7 → 5.1 s, `ore_ont_7409.ofn` 20.1 → 17.9 s; all other controls unchanged.
- V5.6 predecessor witnessing (`Verification/SaturationCompleteness.lean`, `Verification/V5LocalModel.lean`, `Classification/V5Classifier.lean`, `Tableau/V5/Search.lean`): `PredSome` / `PredMin` alternatives in `SatClosed.someClosed` / `minClosed`, parent witnesses in the unravelling truth lemma with the root guarded by `RootSomeOk` (`certifySatClosed_rootSomeOk`, `rootSomeOk_of_noActiveInn`), `checkLocalModel` `allowPred` flag with `checkLocalModel_satClosed_root`, `localRootOk` / `localRootOk_sound`, and search Strategies P and R. `v5NormalizeData` now also triggers on non-SROIQD data ranges inside class expressions. `sio.owl`: TIMEOUT → 3.05 s, `lean_verified: true`, 10,488 strict subsumptions identical to Konclude. No regressions on `foodon.owl` (25.1 s), `uberon-base.owl` (6.7 s), `ore_ont_7409.ofn` (20.1 s).
- V5.6 reflexive non-simple roles (`Saturation/Graph.lean`, `Verification/SaturationCompleteness.lean`, `Verification/V5LocalModel.lean`): `selfCharAffected` restricts the non-simple-characteristic condition to negative `¬∃r.Self` and to positive `∃r.Self` occurring positively in a TBox premise (`posSubAny`, `posSubAny_complete`, `selfCharAffected_of`); `SatClosed.nonSimpleChar`, `certLoopsAndChars`, `checkLocalModel` and `certLocalCertCtx` use it. `sio.owl` complete classes 0 → 615 of 1,585, all exact vs Konclude.
- Faster unsupported-antecedent checks: `conjRefutedAtFast` in the saturation and `conjRefutedBoolFast` (with `conjRefutedBoolFast_sound`) in `certTBoxAnte`, with per-concept flags and dual ids computed once. `foodon.owl` saturation 4.36 → 1.94 s, certification 3.67 → 1.03 s.
- V5 search: `buildSatTransferOpen` lets label transfer skip labels already covered by a transferred saturation label; `v5MapParallel` uses ~64 tasks per worker. `foodon.owl` end to end 45.79 → 24.4–24.9 s with the same 579,583 subsumptions.

- V5 `proveUnsatAux` pruning & indexing (`Tableau/V5/Search.lean`, `8477643`): added `PState.stateHash` + `failed : Std.HashSet UInt64` failed-state memoization, `disjLeafWeight` atomic-first disjunction branching, `tboxByRhs` (Priority 3.5), and precomputed `unsupEntries` (Priorities 1.5 and 3.4); confirmed `nonlocal_role_constraints` is supported in `certifyCoreProblem` (`SaturationCompleteness.lean`). On `sio.owl` 10 s `perf` profiles, `tboxByRhs` eliminated the `26.87%` Priority 3.5 `c.tbox` full scan (`0%`), `proveUnsatAux_spec__9` dropped `24.25% → 18.00%`, and `lean_dec_ref_cold` dropped `18.02% → 11.39%`; wall-time remains flat on `foodon.owl` (`45.92 s`) and `sio.owl` still times out at `30.00 s` due to `solveV5` `.unknown` → `v1` fallback on open disjunctions.
- FastEL hot-path optimizations (`Saturation/FastEL.lean`, `591e8df`, `c985a3c`): eliminated `HashMap.toList`/`.keys` allocations (`hashMapAll`/`sm.fold`) and added `@[inline]`/`@[specialize]` on `allRangeSeq`/`allRangePar`/`mapRangePar`, then replaced hash tables with flat arrays in `CtxWork`, sorted key/witness arrays (`arrBinSearchNat`/`arrBinSearchPair`) in `ELCertState`, dense `existLByA`/`existLRoles` in `ELRuleIndex`, and chunked BSP shards in `saturateFastEL`. `go-basic.owl` (51,986 classes) improved `2.10 s` (`14.27B` cycles) → `1.83 s` (`11.35B` cycles, `-20.4%` CPU cycles) → **`1.76 s`** (vs Konclude `5.71 s`).
- V5.6 unblocking & budget/data-range wiring (`Tableau/V5/Search.lean`, `V5Classifier.lean`, `WiderDataReduction.lean`, `Graph.lean`, `SaturationCompleteness.lean`, `V5LocalModel.lean`, `64cdce3`, `afa557a`, `282c303`): added adaptive budget escalation (`maxLocalNodes`, x4 budget retries, size-proportional node allowance), fixed critical-ABox `origNodeOf` grafting and wired `encodeWiderData` into `classifyV5`, and added nominal/inverse tightening + conjunction-clash pruning. Eliminated `ore_ont_10212.ofn` (`17.26 s → 0.40 s`) and `foodon.owl` (`TIMEOUT >60 s → 44.99 s`) v1 fallbacks; `envo-base.owl` classifies in **`0.94 s`**, `ore_ont_16056.ofn` in **`0.22 s`**, `uberon-base.owl` in **`6.35 s`**, and `ore_ont_7409.ofn` in **`20.92 s`** (`CLASSIFIED`, `lean_verified: true`). Across the 68-ontology SABRINA vs Konclude 0.7.0 suite (`591e8df`): `59/60` ORE 2015 solved (`0` timeouts vs Konclude `58/60`), median ratio **`1.80×`** (down from `2.12×`), `34/62` within `2.0×`, `10/62` faster than Konclude.
- V5.5a+b+c Konclude-parity optimizations (`V5Classifier.lean`, `Search.lean`, `V5LocalModel.lean`, `SaturationCompleteness.lean`, `Saturation/Graph.lean`, `SaturationSoundness.lean`): fine-grained parallel batching in `v5MapParallel`, parallel integer-ID `v5BuildHierarchy`, top-level `parAnd5` in `certifySatClosed` (`st.rep.size ≥ 4096`), precomputed `dualOf`/`existByRoleFiller`/`isAffAllArr`/`checkExistFast`, complementary `[0, 1]` shared models with active `warmV5Cache` (skipping `sharedIdx`-covered nodes) and `sctxBase` reuse, deduplicated single-pass Step 6 `.satNode` materialization + `step6Dirty` convergence + `usedNomOverride` agreement checks (lifting `ore_ont_7409.ofn` shared-model survival from 33 → 69,553/69,567 certified nodes), `hasAffAll`/`unsupClean`/`disjLeavesCache`/removed redundant `transferred` + extracted `sharedStep6Seed`/`sharedStep8Hygiene`, `buildLocInnSets` ($O(\deg_{\text{in}})$ `locInnOk`) + `checkLabSubLL` + `parAllRange4` with kernel soundness proofs in `V5LocalModel.lean`, and V5.5c saturation hot-path fixes (`@[noinline]` zero-RC-bump `State.addPathFact`, empty-`loops` guards in `PathConsequences.advance`/`satStepTriggers`, short-circuited `isNomConcept && isBareNominal` in `satStepExist`). All 4 gates pass (`lake build`, `SabrinaTests`/`LogicTests`, `verify_axioms.py`, W3C 42/42). Verified `--classify --summary-only --workers 16` (`CLASSIFIED`, `lean_verified: true`): `uberon-base.owl` 14.40 → **8.31 s** (-42%, **1.61×** Konclude 5.16 s), `ore_ont_7409.ofn` 33.29 → **20.00 s** (-40%, `ms_saturate` 3,960 → 3,511 ms), `doid-base.owl` 1.56 → **1.09 s**, `cl-base.owl` 0.66 → **0.62 s**, `zfa.owl` 0.22 → **0.20 s**, `go-basic.owl` **1.93 s**, `ore_ont_11948.ofn` 1.008 → **0.89 s**, `ore_ont_1958.ofn` 0.258 → **0.14 s**.
- Lazy CEGAR classification for high-arity multi-variable DL-safe SWRL rules (`SWRLReduction.lean`: `entailsWithRules_of_ground_instances`, `partitionSWRLRulesForCEGAR`, `proposeAndVerifyModelForCEGAR`, multi-head nominal-anchored `encodeGroundRuleSmart`; `OFNQuery.lean`: `classifyWithSWRLCEGAR`), plus Section 12 unit tests in `SabrinaTests/SWRLTests.lean`. Classifies a 30-individual, 4-variable cyclic SWRL ontology ($30^4 = 810{,}000$ eager groundings) in 0.023 s (`engine: swrl-lazy-cegar`, `lean_verified: true`).
- SWRL base-ontology inconsistency fast-path (`SaturationClassifier.isOntologyInconsistentBySat` + `isOntologyInconsistentBySat_unsat`, `SWRL.unsatisfiable_withRules_of_base`, wired into `runQuery`, `runClassifyDocument`, `runRealize`, `runMaterializeDocument` in `OFNQuery.lean`), vacuous-body pruning (`isVacuousBody` / `isVacuousBody_satisfies`), cycle-breaking variable selection (`pickGroundVar` / `pickGroundVar_mem` preserving nominal-anchored unary encodings), and a 20,000-axiom grounding budget (`mapMBudget` / `defaultSWRLGroundingBudget`), with Section 11 unit tests in `SabrinaTests/SWRLTests.lean`. `ore_ont_13880.ofn` drops from TIMEOUT (>60 s) to 0.108 s (`INCONSISTENT_ONTOLOGY`, `lean_verified: true`), and the 60-ontology ORE 2015 sample reaches 59/60 solved & Lean-verified with 0 timeouts (Konclude: 58/60), median 2.12×.
- Step 1a + 1b nominal criticality tightening and V5 critical-individual ABox support (`Graph.lean`, `SaturationSoundness.lean`, `SaturationCompleteness.lean`, `V5LocalModel.lean`, `V5Classifier.lean`, `Search.lean`, `SabrinaTests/V5Tests.lean`): replaced blanket `nomBad` with exact nominal-collapsed chain steps (`canonNom` / `NomCanonTable`) and `min ≥ 2` distinct canonical nominal witnesses; added bare-nominal propagation (`isBareNominal` / `isNomConcept`), `allowCritNoms` shared ABox model stacking (`v5ResolveCritABox`, `v5TryABoxRefute`), and predecessor cloning/deactivation (`toLocalGraphWithOverrides`). Unblocks all 11 SWEET ontologies (42–43 s → ~1.0 s, 0 critical individuals) and Wine `ore_ont_1958.ofn` (TIMEOUT → 0.258 s), with 100% Konclude 0.7.0 class-by-class parity.
- V4.3 complete: dense saturation data layout and RC/allocation elimination (`Saturation/Graph.lean`, `Saturation/RoleAuto.lean`, `Verification/SaturationSoundness.lean`). Batched `st.inn` edge updates in `satStepIdle` (`State.applyInnBatch`), dense `Array`-indexed internal tables (`nominalWatch`, `disjWatch`, `pathFacts`, `PathConsequences.seeds`, `Relevance.witnessedFillers`/`conjTold`, `SatConfig.selfLabels`/`witnessed`), unboxed SoA `WorkQueue`, `@[noinline]` single-field `State` mutators, flat in-place `StepAcc` threaded through `satLoopGo`/`satStepTriggers`/`satStepNode`, flat `StatusAcc` + empty-feature loop guards in `statusWithPaths`, and `O(deg)` `RoleAuto.checkAutoWf`. Zero downstream proof changes in `SaturationCompleteness`, `V5LocalModel`, `V5Refute`, `V5Classifier`, or `Search`. Saturation speedups (`--saturation-report`, all `lean_verified: true`, identical `non_critical` counts): `ore_ont_7409.ofn` 12,140 → 3,998 ms (3.04×), `uberon-base.owl` 1,596 → 651 ms (2.45×), `go-basic.owl` 422 → 166 ms (2.54×), `doid-base.owl` 405 → 151 ms (2.68×), `cl-base.owl` 230 → 90 ms (2.56×), `zfa.owl` 32 → 13 ms (2.46×).
- Saturation criticality for unabsorbed unsupported TBox antecedents (`Saturation/Graph.lean`): `statusWithPaths` now marks active nodes critical (reason `58`, before predecessor spread) whenever an unsupported TBox antecedent (`≤m`, `≥2`, `∀`, negations) is neither satisfied by its RHS nor refuted by a missing positive or dual-present conjunct (`conjRefutedAt`, mirroring `conjRefutedBool`), closing the V5 certification completeness gap on axioms like `(≤1 r.B ⊓ N) ⊑ G`, `≤1 r.B ⊑ G`, and `(∀r.B ⊓ N) ⊑ G` (covered in `SabrinaTests/V5Tests.lean`).
- V5 tableau for critical classes: shared multi-root certified local models, nominal override (`checkLocalModel_sound_at`, `checkLocalModel_sat_and_nonEntails_at`, both in the axiom audit), `ConjRefuted.dualPresent` for unsupported antecedents, ordered `.max` merging with a repair budget. Search is untrusted and every answer passes `checkLocalModel` or `checkIntRefute`. Initial V5 landing classified `uberon-base.owl` in 12.9 s and `ore_ont_7409` in 35.9 s, both `lean_verified`, with zero differences from Konclude 0.7.0. Fixed an `ore_ont_10019` regression in the `maxTightParent` merge. New `SabrinaTests/V5Tests.lean` and `benchmarks/sabrina-vs-reasoners/run_ore_v5_bench.py`.
- Track P merged: streaming RDF/XML parser, 8–14× faster parsing (3.2–5.0× faster than Konclude), with a 12-ontology differential suite. End-to-end certified `--classify`: ZFA 0.51 s, CL 0.77 s, DOID 2.60 s, GO 2.07 s, all `lean_verified` (Konclude: 0.68, 1.29, 2.47, 6.34 s).
- V4.2 complete: per-role regular-chain handling wired into global saturation and V3a/V3b verification (`Saturation/RoleAuto.lean`, `Saturation/Graph.lean`, `Verification/SaturationSoundness.lean`, `Verification/SaturationCompleteness.lean`). Added linear-time runtime soundness certification for `RoleAuto` (`certifyRoleAutoSound`, `certifyRoleAutoSound_sound`, `buildCertifiedRoleAuto_sound`, audited in `scripts/verify_axioms.py`), shared per-role automaton path consequences (`PathConsequences.buildFromAuto` with conservative fallback), antecedent-only `witnessedRestrictions`, lazy path-seed stepping, per-role backward-BFS criticality checks replacing global `composedChain`/`chainAntes`, and hoisted `CoreTBox.index` in `certifySatClosed`. On `ore_ont_7409.ofn`: direct reason-6 critical nodes dropped 99,376 → 1, non-critical classes jumped 3,054 → 30,447 (all matching Konclude 0.7.0, `lean_verified: true`), and saturation dropped 21.3 s → 12.9 s (total 25.1 s → 16.5 s). On `uberon-base.owl`: 2,169/2,169 complete classes exact vs Konclude, `lean_verified: true`, certify 388 ms → 46 ms, saturation 1.63–2.07 s, total 2.52–3.24 s. All OBO and ORE chain parity checks match Konclude with zero mismatches.
- V4.1 complete: certified global-saturation classifier and profile routing (`Classification/SaturationClassifier.lean`: `classifyPureSaturation`, `classifyPureSaturation_sound_complete`; `Classification/Pipeline/Runtime.lean`: `FastEL` routing + `analyzeSaturation` seeding and early-exit).
- V3b complete (closes V3): `Verification/SaturationCompleteness.lean` (sorry-free, strictly standard axioms, 9 headline theorems audited in `scripts/verify_axioms.py`) proves the Konclude unravelling lemma (JAIR 54, 2015, §3.3 Definition 13 & Lemma 14) for full $\mathcal{SROIQ}(\mathcal{D})$ (`unravel_models`, `unravel_named_iff`, `unravel_root_sat_and_complete`), adds `solveDataCSP_edge_origin` (`DataCSP.lean`) and `index_superRoles_rel` (`Interned.lean`), and pairs it with an $O(|\text{active graph}|)$ self-verifying closure certifier (`certifyCoreProblem`, `certifySatClosed`, `certifyCoreProblem_sound`, `certifySatClosed_sound`) and combined V3a+V3b subsumption equivalences (`certified_run_noncritical_sat`, `certified_run_noncritical_subsumers_iff`, `certified_runWithABox_noncritical_subsumers_iff`, `runWithABox_subsumers_sound`). `--saturation-report` now reports `lean_verified`, `certified_core`, `certified_closed`, and `ms_certify`: `uberon-base.owl` certifies `lean_verified = true` in 516 ms (2,178 ms saturation; 2,169/2,169 complete classes matching Konclude 0.7.0), alongside `go-basic.owl`, `doid-base.owl`, `cl-base.owl`, `zfa.owl`, `bfo-core.ofn`, `bfo.owl`, `ore_ont_10004.ofn`, and `ore_ont_10019.ofn`.
- V3a complete: `Verification/SaturationSoundness.lean` (sorry-free, strictly standard axioms, all headline theorems audited in `scripts/verify_axioms.py`) proves end-to-end soundness of SABRINA's global saturation (`satStepExist_sound`, `satStepSelf_sound`, `satStepTriggers_sound`, `satStepNode_sound`, `satStepPop_sound`, `satStepIdle_sound`, `satLoop_sound`, `postClashPass_sound`) and headline guarantees `saturateWithPaths_sound`, `saturate_labels_sound`, `saturate_clashed_unsat`, `run_subsumers_sound`, and `runWithABox_inconsistent_unsat`, with no changes to `Saturation/Graph.lean`.
- V3a checkpoint + V1 complete: `Verification/SaturationSoundness.lean` proves the saturation-state invariant and its preservation by every state operation; V1 completed (`OWL2/Preprocess/Interned.lean`: `Node`, `Table` with self-verifying hash-consing and `Table.WF`, `CoreTBox`, `tbox_iff`, `rules_iff`, chains, role characteristics, and ABox assertions interned with `_iff` theorems; `SabrinaTests/InternedTests.lean`); fixed a queue-sharing copy in `satStepIdle` that made Uberon 18× slower.
- Proven general-RHS existential GCI absorption in `RoleAbsorption.subAbsorbAxiom?` (`lhs ⊑ sup` for arbitrary `sup`, not only named classes), eliminating 6,245 spurious open disjunctions on Uberon (`(¬A ⊔ ⊥) ⊔ ∃r.A` and `(∀r.¬A ⊔ ⊥) ⊔ ∃r.A`). Complete classes match Konclude with zero mismatches: Uberon 2,169 (up from 2,116), both Uberon modules 158 (up from 149).
- Functional-successor merging, local `Self` propagation, nominal dependency tracking, and regular role-path existential propagation in the V2 saturation diagnostic. The graph also propagates clashes from incompatible bounds and eliminates impossible disjuncts.
- V2 saturation: conjunctive premises binarized over interned `.conj` subterms with a smaller-side walk (ELK); Uberon saturation 2.0–2.2 s (2.85 s), same output.
- V2 saturation: at-most restrictions at individuals are critical only when their neighbours can exceed the bound; role characteristics (reflexive, irreflexive, asymmetric, disjoint) are handled on edges and no longer block completeness. 27 ORE inputs with role characteristics: 27,774 complete classes, all matching Konclude.
- Data properties in the V2 saturation: per-node exact data CSP, domain triggers from lower bounds, and data assertions on individuals. ORE sample: 3,387 complete classes in 14 inputs (3,109 in 10), all matching Konclude; `ore_ont_8362` detected inconsistent.
- Individuals in the V2 saturation: assertions become labels of nominal nodes, the paper's Coo and Co⩽ rules replace blanket nominal criticality, and the knowledge base is reported inconsistent when an individual's node clashes or `a ≠ b` / `¬r(a,b)` is violated. ORE sample: 3,109 complete classes in 10 inputs (2,368 in 5), all matching Konclude.
- The V2 saturation report no longer claims completeness when individuals, data-property axioms, keys, role characteristics or SWRL rules are present (`completenessBlockers`); it had marked classes of the inconsistent `ore_ont_8362` complete.
- Scoped witnesses in the V2 saturation diagnostic. Forward universals refine a witness's context, while other sources can still use the shared representative. Lean proves that adding the required labels preserves the witness predicate.
- Experimental global saturation graph on `architecture-v2`, with unit propagation through nested unions, existential antecedents derived from witness edges, and a `--saturation-report` diagnostic that can be compared against Konclude.
- Checked deterministic saturation for non-Horn class contexts. Unit disjunctions and compatible cardinality thresholds can derive certain labels before search. Completion graph proposals can reuse those labels and their witness requirements.
- Proven cardinality absorption (O). Definitions whose body has a counted conjunct `≥n r.f` or `=n r.f` (`n ≥ 1`) are absorbed like existential definitions, so their reverse direction fires only at nodes with an `r`-successor in `f` instead of splitting at every node holding the body's named part. Satisfiability preservation reuses `absorbList_sat_iff`.
- Proof-backed incremental model checking (R.2). `checkCBExtension` checks an extension of an already checked completion graph by rechecking class axioms only on the nodes that can see the change, and there only the axioms a node's classes can trigger (verified guard index). `checkCBExtension_sound` proves this gives the same guarantee as the full checker. Merges, grafts and at-most extensions use it, and extensions are built by `extendCBModel` so that untouched nodes share storage with the cache.
- Indexed non-Horn saturation (R.4). Labels are mirrored in a hash set with the strongest bound per counting restriction, so `certain` is answered by lookups instead of list scans; `@[csimp]` equalities (`saturate_eq_fast`, `namedConsequencesFrom_eq_fast`) keep the proofs on the list definitions. Uberon modules classify about 28% faster.
- Change-proportional completion-graph extensions (T). Incremental adjacency consistency (`checkAdjConsistent_of_ext`), prepared per-graph check data (`ExtPrep`, `checkCBExtensionPrep`), role closure over new edges only, incremental graph completion, and a proof that a model checked against an ontology is checked against its modules (`checkCBCanonicalModel_subset`, `CompletionCache.restrict`). Uberon class completion 15 s → 11.8 s. One global graph for all modules is implemented and sound but off by default until repair is change-proportional.
- Witness merging (U). Refutes `a ⊑ D ⊓ ≥n r.Y` by merging `a`'s `r`-successors in `Y` into one checked node; settles 11 of Uberon's 23 residual class-completion pairs.
- Private witnesses for pseudo-model merging (U): a retry with fresh witnesses labelled only with saturated classes, avoiding labels that repair added to shared witnesses for other contexts.
- Checked non-Horn completion on fixed graphs. Propagate universal and cardinality constraints across edges, and resolve outstanding label choices once per class group before cached tableau search.

### Changed

- Reorganized `packages/sabrina/Sabrina` source layout by reasoning layer (`V0`: `Core/`, `IO/`, `Data/`, `Preprocess/`, `Saturation/`, `Verification/`, `Tableau/`, `Classification/`, `ABox/`, `Rules/`, `Legacy/`, `CLI/`).
- Completion-root certificates (`CheckedCompletionRoot`) now carry the semantic fact that the model satisfies the module, which both the full and the incremental checker prove.
- Share checked completion graphs and deterministic query preparation across classification queries with identical locality modules. Replay checked countermodel roots across class groups and apply their evidence before dispatching later exact queries.

### Fixed

- Fixed V5 `uberon-base.owl` regression in `Tableau/V5/Search.lean` (`V5SearchCtx.hasAnyNom` guard on `cnt ≥ 2` nominal-split fallback in `searchSatAux`, `isUnsupportedAntecedent` filter in `collectUnsupDuals`, and moving broad `unsupTBox` backward-chaining in `proveUnsatAux` to Priority 3.4 while keeping Priority 1.5 restricted to chained `unsupTBox` RHS conjuncts): `uberon-base.owl` classifies in 14.40 s (`lean_verified: true`) and `ore_ont_7409.ofn` in 33.29 s (`lean_verified: true`).
- Fixed 6 completeness edge cases in `Saturation/Graph.lean` uncovered by the V3b unravelling proof (negative nominal representative lookup and criticality spread; composed transitivity chains; nominal-bridged chains in `nonlocalRoots`; inverse-pair role disjointness on edges; positive `Self` in `charRoles`/`nonSimpleChar`; full nominal-representative sweep in `negObjAssertions` and descending `.some`/`.min 1` in antecedent collectors), with `SaturationSoundness.lean` updated and regression tests added in `SaturationGraphTests.lean`.

## v1.2.6 (2026-11-30)

Speed recovery on expressive ORE inputs. Times use 16 workers, and both
outputs are CLASSIFIED, `lean_verified`, and identical to Konclude's hierarchy:
`ore_ont_11064` goes from over 10 s to 0.72 s (225 classes, 566 subsumptions),
and `ore_ont_16738` from killed after 4 min at 2.4 GiB to 2.9 s at 195 MiB
(2,993 classes, 17,242 subsumptions). A 26-input ORE sample matches Konclude
wherever both reasoners finish, and no input is slower than in v1.2.4.

### Added

- `xsd:double` and `xsd:float` in the exact SROIQ(D) data-range fragment. The Venn sampler draws witnesses from the unit-exponent band of each format and falls back to the whole finite value space for larger requests (`FloatFormat.allFinite`, `binary64_contains_unit`, `binary32_contains_unit`). `samplePartition_complete_of_lt` is reproved, so queries with these datatypes reach the cached exact tableau instead of the wider-datatype encoding.
- Data-property domain rule in the bounded model proposer (`dataDomainStep`): a label `∃dp.R` or `dp = v` fires `D` for each normalized domain `∃dp.Literal ⊑ D`, with a per-item soundness proof.
- Per-decision role-automaton transition table (`GuardAdvance`), proved equal to `Guard.advance`, with states pointer-shared from the residuals of each role language.
- Computed `hashCode` fields on `PathRegex` and `Concept`, and pointer/hash-first equality that replaces the derived instances in compiled code only (`@[csimp]`, proved by `Subsingleton.elim`); `decide` and `rfl` proofs still reduce the derived instances.
- Checked grafts of TBox-only witnesses onto the verified ABox model for any module with ABox content, repaired before `checkModel` with `∃r.{a}` edges, role-hierarchy closure, `sub ⊑ ∀r.B` atoms, and told subsumers (`addNominalEdges`).
- Batched merges of named individuals in one proof-carrying proposer transition (`batchNominalMerge`).
- Pipelined satisfiability sweep (`sweepKPSatPipelined`, proved equal to the sequential sweep by `sweepKPSatPipelined_eq`): the next batch's queries start before the current batch finishes.
- `--profile-pairs` traces each satisfiability query (`sabrina-sat-start`/`sabrina-sat-done`) and its decision stages.

### Changed

- Exact tableau: the closure-encoded forest is compacted every step; asymmetry and role-disjointness clash checks scan stored edges instead of all node pairs; guard membership uses a hash index shared once per step; Bloom keys use `1 <<< k` with `k < 31` instead of `2 ^ k`, which allocated through GMP.
- Folded open leaves carry data witnesses from the root and node data CSPs (`foldForestData`), so they can pass `checkModel` and refute other candidate pairs.
- The checked module-model pair stage runs for every left-module size (it required at least 3,000 axioms).
- Batch seeding takes the O(component) nominal check first; when many classes of rejected batches remain uncovered, it grafts them onto the base ABox model and splits failing batches (`graftSeedsSplit`). Seeding runs one task per batch.
- The bounded proposer indexes only the added labels after label-only steps (`extendBranchIndex`) and keeps edge membership as a set with one soundness invariant.
- ROADMAP: completed milestones (including J.1, the landed parts of L, the v1.2.5 SWRL bounded-successor work, and P) are separated from planned milestones and known issues.

### Fixed

- `ore_ont_11064` no longer stalls in the satisfiability sweep on `KISAO_0000283`/`KISAO_0000355`.
- `ore_ont_16738` no longer re-derives the same ABox in the proposer for every satisfiability query.

## v1.2.5 (2026-11-29)

### Added

- Lean proofs for a finite SWRL arithmetic value bound. Compressing natural number slots preserves equality, order, and the exact semantics of `swrlb:add(out, x, 1)`. Functional named data edges admit one optional slot per name and property.
- Lean proofs for transporting compacted named data values through OWL interpretations. Compatible models preserve class expressions and axioms and satisfy generated nominal range restrictions.
- Added a checked admission diagnostic for bounded SWRL successor rules, with a Lean proof that its generated named ranges preserve OWL satisfiability.
- Proved that named value compaction also preserves admitted SWRL rules, including copies, shared body variables, and successor comparisons and outputs. The bounded nominal ranges now preserve satisfiability of the combined OWL and SWRL theory.
- Added Lean-verified exact classification for admitted bounded SWRL successor rules. The original ORE 714 ontology with all eight rules now classifies in about 0.114 s at 16 workers.

### Fixed

- Preflight recursive SWRL value generation without enumerating individuals or encoding OWL axioms. Candidate budget exhaustion returns UNSUPPORTED quickly, and feedback chains that stabilize within the budget still use normal grounding.
- The classification CLI now tries the checked bounded path first for inputs whose rules are in the admitted functional-successor fragment (`lowerBounded` tried before ordinary lowering; ordinary grounding remains the fallback and the honest UNSUPPORTED path for inputs outside the fragment). Self-edge anchoring to explicit nominals (`requiresNominalSelf`/`groundAllRulesNominalSelf`) lets transitive roles carry self properties without `ObjectHasSelf` on a non-simple property.

## v1.2.4 (2026-11-29)

### Added

- CI workflow on every push to `main` and every PR (`.github/workflows/ci.yml`): `lake build` (default, full workspace) via `leanprover/lean-action@v1`, plus the axiom audit (`scripts/verify_axioms.py`) and the W3C OWL 2 DL conformance gate (`benchmarks/w3c-owl2-conformance/run_w3c_conformance.py`) — the same three gates as local verification.
- README opens with the wide SABRINA banner (`images/logo.webp`, cropped to its artwork bbox with a small padding) and a recolored variant (`images/logo-dark.webp`) for dark backgrounds — building fill lifted from `#001030` to `#2A4470` while the bright-blue accents stay untouched.
- `images/social-preview.png` upscale template (1280 x 640, LANCZOS + sharpen + dark brand background) built for the Social preview — the user uploaded the final image directly in the repository settings.
- SWRL concrete-value grounding threshold bail: `groundConcreteRules` now throws a descriptive UNSUPPORTED once the fact set exceeds 32, turning the unbounded-CEGAR hang (ore_ont_714, ~2-3 min) into an honest exit 2 in ~5 s.
- CLI_USAGE.md — full flag reference for sabrina-query and sabrina-session, now tracked in the repository.

### Changed

- README.md rewritten as a public-facing capability doc: wide logo at the top, CI badge, 106 headline theorems + W3C 42/42 gates, coverage of the OWL 2 DL/SWRL/services stack, quick start at 16 workers, and an honest Architecture section (EL++ → FastCB → verified-model seeds → sat sweep → Horn-encoding refutation → exact tableau, finite-then-full) plus the conceptual techniques (verified models as gate-kept candidates, O(1) coverage, locality, role absorption, forest fold, role-axiom closure, untrusted parallelism, W3C validation). LaTeX math notation replaced with plain text throughout.
- All `-`-long-dashes in the README replaced with simple hyphens.
- `images/icon.png` removed — social preview is served from GitHub repository settings directly.

### Fixed

- Default `lake build` broken by the L-O commits (`Transitions.lean`, `TextbookSRIQABoxAdmissionExamples.lean`): both example modules commented out in place, with their original content preserved below a `-/` banner and the regression tracked in ROADMAP.md. The pipeline (`SabrinaTests`, `sabrina-query`, W3C gate) was unaffected.

### Added — engine work below (formerly Unreleased)

- `--profile-pairs` reports residual classification candidates, module sizes, bounded visits, stage times, and pair verdicts on standard error.
- `--profile-pairs` also reports the path that settled each pair, folded-model attempts and checks, and the final status of every candidate. `run_expressive.py` uses these to count pairs settled by each path, pairs pruned without a query, and unfinished pairs.
- Role absorption for definitions `X ≡ D ⊓ ∃R.F` (`RoleAbsorption.lean`). Exact subsumption checks decide the module rewritten to `X ⊑ D ⊓ ∃R.F`, `F ⊑ ∀R⁻.Y`, and `D ⊓ Y ⊑ X` with fresh reserved `Y`. Lean proves that the rewrite preserves satisfiability, also under added prefix-free axioms such as the query witness (`absorbOntology_sat_iff`, `absorbOntology_append_sat_iff`).
- The exact tableau computes the oriented role list once per decision instead of once per node pair in every guard sweep. It also builds its problem-level indexes once per decision.
- The exact SROIQ(D) tableau unfolds TBox inclusions lazily. An inclusion whose left-hand side has a positive named conjunct missing from a node's label needs no rule there, because the unraveled model makes that conjunct false (`Concept.lazyTriggers`, `holds_lazyTrigger`, `unraveled_not_holds_of_absent_trigger`). The TBox sweep is node-major over an index of inclusions by first trigger, with a Lean completeness proof. TBox membership tests use the shared per-state hash index. The forced-consequence pass also skips lazily satisfied inclusions.
- Classification refutes residual candidates `a ⊑ b` before exact queries with checked models of a Horn encoding of `a ⊓ ¬b` (`FastCB/NegRefute.lean`). A fresh class below `a` and disjoint from `b` gets one-step negations of `b`'s definition. One consequence-based saturation serves all candidates of a left-hand class. `harvestVerifiedCBModel` must accept the repaired model before a refutation is used. On Uberon this refutes 467 of the 630 candidates that locality leaves; Konclude confirms 602 of those 630 are non-subsumptions.
- `repairCBCanonicalModel` no longer adds definition labels that are told-disjoint with a node. When it copies witness edges from a node with `x ⊑ ∀p.t` obligations, it uses a private successor that carries `t`. Optional node-level `avoid` sets and `addPrivateTree` support targeted repairs.
- Exact subsumption checks on the plain SROIQ(D) route decide the counter-problem directly and fold the open leaf into a finite candidate countermodel (`ForestFold.lean`). Classification keeps the candidate only if `checkModel` accepts it, and then uses it to refute other pairs. Lean proves that the returned verdict equals the exact decision procedure's.

### Changed

- Exact and cached tableau search keep an unsatisfiability cache. Every clash explanation found in a refuted branch (a `NodeClash`: labels jointly unsatisfiable at any element of any model) is stored, up to 32 per decision. A state where some node holds all premises of a cached clash closes at once through `checkClashAnywhere`, whose soundness follows from the clash's own proof.
- The exact SROIQ(D) tableau uses anywhere pairwise blocking, as Konclude and HermiT do. A blocker is any earlier non-root node that is itself unblocked and matches the blocked node, its parent and the edge between them; roots and children of roots are never blocked. Blockers are assigned in node order, filtered by a set-invariant Bloom key, and computed once per step. `BlockingValid` drops the ancestor requirement. `reblock_valid`, the depth bound `unblocked_depth_le` and the forest unraveling are reproved, so soundness, completeness and termination are unchanged. On `ore_ont_11064`, the satisfiability of `KISAO_0000367` goes from unresolved after 71 s to a 69-node model in 2.4 s.
- Role absorption covers more existential antecedents. An existential conjunct is moved to its filler in either operand order, a bare existential antecedent `∃r.f ⊑ e` becomes `f ⊑ ∀r⁻.e`, and an equivalence between two unnamed classes is split into both inclusions before absorption. Lean proves each rewrite equivalent in every interpretation. On `ore_ont_11064`, this removes the GCIs that split at every node of class `KISAO_0000367`.
- Drop subclass inclusions with an `owl:Nothing` antecedent during exact role absorption, including empty disjuncts exposed by union splitting. Lean proves that the rewrite preserves satisfaction in every interpretation.
- Give residual classification pairs a finite exact attempt before submitting the unresolved pairs as independent full decisions, ordered by locality-module size. The verifier awaits a full result only if the pair still needs evidence.
- Reuse the exact tableau's equality-checked forest snapshots in cached search so generations and merges cannot accumulate unbounded lookup chains. Pair profiling reports the candidates left open by cached class completion.
- Close conflicting qualified bounds on the same role before witness generation when their fillers are identical, the upper filler is top, or a proven chain of named subclass inclusions connects them. The two bound labels form a checked conflict for backjumping.
- Defer qualified at-most choices until the other tableau rules are exhausted, and let cached search backjump when a checked branch clash already holds in its parent.
- Guard `NegRefute` to left-modules with at least 3,000 axioms, check the initial canonical model before running `repairCBCanonicalModel`, skip rebuilding `LocalityIndex` on valid full models, and remove serial per-LHS retries. This recovers Cell Ontology (`cl-base.owl`) from ~16.5 s back to 5.32 s while preserving all 467/630 Uberon refutations.
- Saturation-guided exact completion (`FastCB/LocalCompletion.lean`): after the negation pass, each undecided candidate `a ⊑ b` runs the exact tableau on `a ⊓ ¬b` with witnesses for named classes reused from a checked consequence-based model of the module instead of expanded (`decideCached`, with a step budget). A refutation of that search is proof-carrying (`decideCached_unsat`, `decideSROIQDCached_unsat`), so the candidate is entailed. An open forest is grafted onto the cached model with role-axiom closure and forward inclusion closure, and it refutes the candidate only when `checkCBCanonicalModel` accepts it. On Uberon this proves 26 of the 28 entailed residual candidates and refutes the previously stuck pair `UBERON_0001645 ⊑ UBERON_0010314` in about 50 ms of search.
- Consequence-based saturation, canonical model construction, model repair and local completion update `HashMap` entries with `alter` instead of `insert` of a `getD` result. The old form kept the previous value shared, so every append copied the whole array or set. On Uberon, `repairCBCanonicalModel` drops from 9.7 s to 3.2 s and model construction from 1.2 s to 0.4 s, and global FastCB from about 23 s to 11 s at 16 workers.
- Classification settles residual candidates class by class. One checked module model per left-hand class serves all of its tests, which replaces the separate saturation of the Horn-encoding negation pass (still used when the module model fails its check). The cached tableau first builds a model of `a` alone (`cachedClassCheck`), then one of `a ⊓ ¬b₁ ⊓ … ⊓ ¬bₙ` over all remaining candidates (`cachedMultiCheck`). Each accepted graft refutes every candidate missing from its root. Only the rest get per-pair checks, with an entailment-only retry for candidates defined with a qualified at-least restriction. Groups run one task each (`mapDynamic`, proved equal to `List.map`) instead of in contiguous chunks. On Uberon at 16 workers, the combined stage refutes 107 candidates by class models and 435 by multi-candidate models, proves 26 entailments, and leaves 40 open in about 21 s, where the negation pass and the previous cached stage took about 30–43 s.
- The cached exact check reuses a witness only when it is compatible with its node. The skip rule now sees the node labels and the witness role. A cached node must meet every universal `∀s.D` there with `r ⊑ s` (including `s`-successors for transitive `s`) and must not count towards an at-most restriction on a super-role. What it sends back along the converse role, through lazily unfolded inclusions and absorbed conjunctive triggers, must not unfold to a literal negated at the node. Grafting points only the witnesses that stayed skipped at cached nodes. Forward closure adds told existential witnesses instead of copying every edge of a cached node. The production stage uses a 400-step budget and skips candidates already refuted by an earlier world of the same class. On Uberon at 16 workers, the stage settles 25 entailments and refutes 108 of 163 pending candidates (previously 1) in about 15 s (previously 43 s). `--profile-pairs` reports stage markers and the remaining unknown pairs.
- Role absorption also covers inclusion antecedents. Each of three passes rewrites `lhs ⊑ X`, where the conjunction `lhs` contains an existential `∃r.f`, into `f ⊑ ∀r⁻.Y` and `rest ⊓ Y ⊑ X` with a fresh name under its own reserved prefix, so definitions with up to four existentials become deterministic triggers. Lean proves each pass and the full pipeline preserve satisfiability, also under added axioms free of the reserved prefixes (`subAbsorbPass_append_sat_iff`, `absorbOntology_append_sat_iff`).
- The exact tableau applies forced label and guard batches before the full rule sweep and runs the sweep only when nothing is forced; the label, blocking, and edge indexes are built once per step. The collectors scan the newest nodes first and stop after a small window once they find items, and they no longer recompute blocking, since a forced item is sound and strict at any node. Concept hashing is limited to the top three levels. On the stuck Uberon pair, 3,000 search steps now take about 20 s instead of about 28 s, and the fairness proof covers the new step order.
- Batch forced deterministic guard starts, edge guard propagation, and guard-accept fillers into single exact tableau updates (`BlockedForest.addGuards`, `SROIQStrictStep.addGuards`), with per-guard soundness proofs and strict measure decrease.
- Batch forced deterministic label additions (conjunction parts and triggered TBox consequents) into a single exact tableau update (`BlockedForest.addLabels`, `SROIQStrictStep.addLabels`), with per-label soundness proofs and strict measure decrease.
- Apply verified existential disjointness absorption to all eligible pairs in an OWL disjoint class group, including groups with more than two members.
- Share the exact tableau's blocking decisions across each sweep and use stored forest edges for role inclusions and guard propagation. Lean checks the blocking lookup equality and proves that the edge list covers exactly the forest's edges.
- Move conjunctive existential premises and disjointness between two existential restrictions to inverse-role universals before exact tableau search. Lean proves model equivalence for both rewrites.
- Split union antecedents into separate inclusions and encode object property domains as ranges of inverse properties before exact tableau search. Lean proves that the rewrites preserve satisfiability with the query axioms appended.
- Snapshot all exact tableau forest lookup fields every eight search levels. The compiled lookups use arrays, with a Lean equality proof for the complete forest snapshot.
- Deduplicate concepts in tableau closures and inclusion triggers with a hash set. Lean proves equality with the original list deduplication, including first occurrence order.
- Intern concept and model fact keys into integer IDs with packed membership words. Reuse the tableau label index across additive transitions and resolve repeated symbols once per scan.
- Evaluate each key class once per model world and check key collisions among named instances of that class. Enter the exact subsumption solver directly after an unsuccessful bounded attempt on admitted inputs.
- Intern RDF/XML subjects and predicates in first-seen order and cache Turtle predicate names.
- The exact tableau checks indexed, forced TBox consequences before splitting on an undecided inclusion. It shares the blocking status for the TBox sweep.
- Exact tableau search lazily compiles and shares role languages across states for each normalized problem. Lean checks that the cached lookup equals the original compilation.
- Exact tableau label passes stop once a rule finds a step. Label and clash checks share a per-state concept membership index with a proof of agreement with the original lists.
- Exact tableau list scans reuse one callback throughout the scan. A Lean equality proof preserves the first selected step and the result of a complete scan.
- Exact pairwise blocking shares lazy membership indexes for node and parent labels. Lean proves that the compiled blocking pass chooses the same ancestors as the original pass.

## 1.2.3 (2026-11-27)

### Added

- Kernel-verified consequence-based partial models for nearly-Horn ontologies. `checkCBPartialModel` verifies a model on a bottom-locality signature. `checkCBDisjointPartialModel` verifies a disjoint component that can be joined to a model of a consistent ontology, including mixed TBox and ABox inputs with nominals, keys, and datatype axioms.
- Canonical model checks for irreflexive, asymmetric, and pairwise disjoint object properties.
- Checked canonical-model repair for positive unions, qualified minimum and exact cardinalities, self restrictions, and equivalence definitions. Countermodel harvesting intersects class memberships across verified witnesses. A separate checked model can cover declaration-only classes.

### Changed

- Memoized shared RDF blank nodes during OWL mapping and retained the kernel-reducible mapping path.
- Improved non-Horn tableau search with nominal target reuse, cardinality and data-value GCI triggers, complex-premise propagation, nested-disjunction unit propagation, and more precise clash blame.
- Prioritized existential expansion over role-chain composition, pruned unused chain results, and deduplicated subsumed links. Large classifications skip expensive full-ontology tableau model seeding.

### Verification

- `SabrinaTests` and both CLI executables built successfully with Lean 4.35.0. W3C conformance passed 42/42 cases. The foundational-axiom audit passed for all 100 headline theorems and found zero `sorry`, `admit`, or custom axioms in the packages.

### Benchmarks

Classification used eight workers in the same Lean 4.35.0 container. The FPSO-BS run used the import catalog. The Horn-SHIQ scale benchmark used summary output.

| Input | Handover build wall time | Release wall time | Classes | Unsatisfiable | Subsumptions | Lean verified |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `fpeo.ttl` | 2.399 s | 2.398 s | 1,759 | 0 | 12,055 | Yes |
| `cl-base.owl` | 5.784 s | 5.779 s | 5,639 | 0 | 50,796 | Yes |
| `hp-base.owl` | 42.654 s | 42.226 s | 22,670 | 0 | 226,126 | Yes |
| 50k Horn-SHIQ | 2.04 s | 2.01 s | 50,008 | 1 | 147,516 | Yes |
| `uberon-base.owl` | 90 s timeout | 180.104 s timeout | — | — | — | No result |

The experimental witness-cloning pass violated qualified exact-cardinality and disjointness axioms and sent classification through expensive Horn strengthening. With that pass removed, the checked consequence-based models cover all 15,756 classes used in Uberon axioms and reduce the unresolved candidates to 718 pairs across 194 classes. Exact tableau classification of the remaining candidates still exceeds the benchmark limit.

## 1.2.2 (2026-11-27)

### Added
- **Kernel-verified Horn-$\mathcal{SHIQ}$ consequence-based saturation engine & zero-tableau complete classifier (`FastCB/Normalize.lean`, `FastCB/Saturate.lean`, `FastCB/Canonical.lean`, `FastCB.lean`, `tests/SabrinaTests/FastCBTests.lean`):**
  - Integer-interned Horn-$\mathcal{SHIQ}$ normalizer (`extractHornSHIQ`, `extractHornSHIQ_sound`) with converse-paired role IDs, binary role-chain decomposition, Kazakov transitive-universal expansion (`expandTransAll`), and `isPureHornSHIQ` detection.
  - Worklist-driven Horn-$\mathcal{SHIQ}$ context saturation (`saturateHornSHI`) covering conjunction, existential, universal, inverse universal, role hierarchy/chains/reflexivity, bottom propagation, and `maxOne` sibling-merge (`LinkJust.siblingMerge`) and inverse parent-child merge (`SubJust.parentMerge`) rules for `FunctionalObjectProperty`, `InverseFunctionalObjectProperty`, and qualified `≤1 R.B`/`=1 R.B`, backed by parallel linear-time certificate verification (`checkCBSound`, `checkCBSound_holds`, `runFastCB_subs_sound`, `runFastCB_unsats_sound`, `runFastCB_workers_eq`).
  - Parallel kernel-verified CB canonical model checker (`CBCanonicalModel`, `checkCBCanonicalModel`, `checkCBCanonicalModel_sound`, `checkCBCanonicalModel_counter_sub`, `checkCBCanonicalModel_witness_sat`) and zero-tableau complete classifier `classifyFastCB` (`classifyFastCB_workers_eq`) wired ahead of KP enhanced traversal for pure Horn-$\mathcal{SHIQ}$ TBoxes (2,008-class Horn-$\mathcal{SHIQ}$ TBox classified in 0.65 s / 84 MB; 5,008-class in 3.82 s / 96 MB).
  - Pre-seeding of KP enhanced traversal from verified CB subsumption and unsatisfiability lower bounds on general non-Horn ontologies.
- **Fast ABox classification, realization, and materialization (`FastClassification/Runtime.lean`, `Materialize.lean`, `SROIQD/Search.lean`):**
  - TBox disjoint-component fast path (`TBoxFastCtx`, `counterWithoutIndividuals`, nominal-right GCI simplification, parallel component batch checking) for batch seeding, class sat/subsumption queries, and `SubObjectPropertyOf` on large ABoxes.
  - Strictly monotone positive ABox forward-chaining closure (`computePositiveABoxClosure`), 2-hop ego-neighborhood monotonicity locality (`ABoxEgoIndex`), kernel-checked soft-negative countermodel refutation (`proposeSoftIndividualModel`), and two-phase role witness harvesting.

### Changed
- Removed the fragment-specific JSON query formats. Use the OWL 2 document or unified SROIQ(D) query interface. JSON query results use `sabrina-result-v1`.
- Split fast classification into EL (`FastClassification/EL.lean`), certified reference (`FastClassification/Reference.lean`), and optimized runtime (`FastClassification/Runtime.lean`) modules and removed unused private declarations.
- Updated package versions, `CITATION.cff`, `ROADMAP.md`, and `scripts/verify_axioms.py` (93 headline theorems) for `v1.2.2`.

## 1.2.1 (2026-11-27)

### Changed

- Reuse checked models across class satisfiability, subsumption, and object-property inclusion queries. Compute each parallel query batch once and reuse its answers.
- Speed up tableau equality merges, model checking, ontology normalization, and RDF import processing.
- Lower DL-safe SWRL rules with an auxiliary guard on larger ABoxes. Classification and materialization omit the guard from their output signatures and retain its axioms during reasoning.

## 1.2.0 (2026-11-27)

### Added
- **Kernel-verified DL-Safe SWRL rules (`SWRL.lean`, `SWRLBuiltins.lean`, `SWRLReduction.lean`, `FunctionalSyntax.lean`, `RDF/OWLMapping.lean`, `RDF/Serialize.lean`, `StrictTyping.lean`, `Materialize.lean`, `CLI/OFNQuery.lean`, `CLI/SessionMain.lean`):**
  - Orthogonal DL-Safe SWRL AST, Direct Semantics, and DL-safety validator preserving `Sabrina.OWL2.Axiom` compatibility.
  - W3C Functional-Style Syntax (`DLSafeRule`), Turtle 1.1, and RDF/XML 1.1 (`swrl:Imp`) parsing and serialization with kernel-verified RDF round-trip (`owl2_rdf_swrl_roundtrip`).
  - Kernel-verified local data-variable and facet built-in roll-up (`rollupOneDataVar_holds_iff`), body-only individual-variable tree roll-up (`rollupOneIndVar_holds_iff`), direct single-individual grounding (`encodeSingleIndGroundRule_holds_iff`), nominal-guarded unary encoding (`encodeUnaryRule_holds_iff`), smart partial grounding (`encodeDLSafeRule_holds_iff`, `groundAllRules_sat_iff`, `groundAllRules_entails_iff`, `decideRealWithSWRL_iff`), and verified lazy CEGAR grounding (`decideWithSWRLFast?`).
  - Multi-rule concrete fixpoint chaining across arbitrary rule ordering and data subproperties, plus rule-level source-property pre-filtering.
  - Extended `swrlb:*` built-in coverage: exact arithmetic (including `pow` and `roundHalfToEven`), string operations (including `normalizeSpace`, `translate`, `substringBefore`, `substringAfter`, and regex `replace` with capture groups and ordered alternation), temporal/duration built-ins, and unconditional `builtinToDataRange_real_iff` for order, `matches`, and `stringLength`.
  - Inferred `DataPropertyAssertion` materialization (with opt-out option), SWRL entity-declaration checks under `--strict-owl2dl`, and SWRL-aware minimal justifications surfacing `DLSafeRule(...)`.
- **Non-EL tableau and justification speedups (`SROIQD/Model.lean`, `SROIQD/Search.lean`, `SROIQD/Termination/SROIQSearch.lean`, `Classification.lean`, `FastClassification.lean`, `Justification.lean`):**
  - Generalized GCI absorption (`absorptionPremises_sound`) to arbitrary $n$-ary positive atomic/nominal/self/data-value conjunctions (`A₁ ⊓ … ⊓ Aₙ ⊑ C`) and nominal-anchored / disjunctive nominal-guarded axioms (`nominalDisj?_sound`, `nominalGuard?_sound`), with direct label and ABox-edge existential triggering and deferred splitting.
  - Dependency-directed backjumping in both bounded and exact tableaux.
  - Parallel non-EL TBox classification, ABox realization, and batch-parallel Reiter Hitting-Set Tree (HST) justification enumeration via `Task.spawn`, with kernel-proved worker-count invariance (`findAllUnsatJustificationsParWith_workers_eq`, `findAllJustificationsParWith_workers_eq`) and soundness (`findAllUnsatJustificationsParReal_sound`, `findAllJustificationsParReal_sound`).

### Changed
- Scaled default SROIQ(D) world limits (`Limits.forProblem`) with input individuals.
- Updated package versions and `CITATION.cff` to `1.2.0`; expanded `scripts/verify_axioms.py` to 84 headline theorems.

## 1.1.1 (2026-11-26)

### Added
- Parallel, integer-interned, kernel-verified $\mathcal{EL}^{++}$ classifier (`FastEL.lean`) using `Task.spawn` context-sharded BSP saturation, parallel $O(|S| + |R|)$ rank-stratified soundness verification (`checkCertSound_entails_sub`, `checkCertSound_inconsistent`), parallel $O(|\mathcal{O}| + |S| + |R|)$ single global canonical model completeness verification (`checkCanonicalModel_sound`, `checkCanonicalModel_counter_sub`), and parallel sparse transitive reduction (`classifyFastELCore_sound_complete`, `classifyFastELToHierarchy_sound_complete`).
- CLI file-mode classification flags `sabrina-query --classify <in> [--summary-only] [--workers <n>]`, unit/cross-check suite (`FastELTests.lean`), and 1k–350k class scale benchmark (`benchmarks/fast-locality/bench_fast_el_scale.py`, 350,000 classes / 487,495 axioms / 8.41M subsumptions certified in 8.25 s).

### Changed
- Replaced quadratic `List.contains` deduplication in `Classification.dedupIRIs` with $O(N)$ `Std.HashSet` deduplication and replaced quadratic `ontologySig` scanning in `EL.normalizeEL` with a linear structural prefix check.

### Fixed
- **RDF loader metadata & import-closure declarations (`RDF/OWLMapping.lean`):** Preserved all non-`rdf:type` triples on named and blank-node `owl:Ontology` headers as ontology annotations (W3C OWL 2 RDF Mapping Table 4) without requiring explicit `owl:AnnotationProperty` declarations; added standard metadata vocabulary fallback (`dcterms:`, `dc:`, `skos:`, `vann:`, `oboInOwl:`, `foaf:`) for undeclared entity annotations; implemented two-phase import-closure declaration sharing (`AllDecl(G)`, W3C §3.1.2 Table 5) across reachable imports.
- **Multi-datatype preparation & solver scaling (`WiderDataReduction.lean`, `WiderDataAlgebra.lean`, `WiderDataCore.lean`, `DataRangeExact.lean`, `DataCSP.lean`, `StringLengthCells.lean`, `DataRanges.lean`, `SROIQD/Search.lean`, `Classification.lean`, `CLI/OFNQuery.lean`):**
  - Replaced full $2^N$ `vennPartitions` with kernel-verified family-, subtype-, `oneOf`-, and interval-pruned partition builders (`prunedWiderPartitions`, `prunedExactPartitions`).
  - Filtered empty intervals in `subtractRatBoundsOne`, `subtractNatBoundsOne`, and `subtractBoundsOne` to prevent $O(2^m)$ interval-difference blowups.
  - Made `widerCandidates` and `vennCandidates` family-targeted with early-stopping distinct filtering (`takeDistinctFilter`), and capped/deduplicated character options in `StringLengthCells.substitutions` (`takeDistinctChars`) before Cartesian expansion.
  - Capped `SolvedRange.finiteValues?` integer-interval enumeration (`< 1024`) so wide subtypes (`xsd:int`, `xsd:long`) never materialize $2^{32}$ / $2^{64}$ elements.
  - Enabled verified `SROIQD.propose` + `checkEvidence` fast path ahead of exhaustive `decideRealOntology?` on ordered/string-facet/wider-admissible `owl:real` problems, skipped redundant model construction on deterministic same-node tableau steps, and avoided building `fallbackCandidates` when solved-range candidates suffice.
  - Added generic regression tests (`RDFAndDatatypeScalingTests.lean`) and CLI benchmark (`benchmarks/datatype-scaling/run_datatype_scaling.py`).

## 1.1.0 (2026-11-25)

### Added
- Kernel-verified inferred OWL file materialization (`Materialize.lean`, `RDF/Serialize.lean`) exporting asserted and entailed axioms (class hierarchy, object property hierarchy, class and object-property realization, `SameIndividual`) to `.ofn`, `.ttl`, and `.owl` (RDF/XML) via `sabrina-query --materialize <in> -o <out>` and `"sabrina-materialize-v1"`, proved sound and model-preserving (`materializeWith_entailed`, `materializeReal_entailed`).
- Kernel-verified fast classification (`FastClassification.lean`): single-pass polynomial $\mathcal{EL}^{++}$ classification (`classifyELSinglePass_sound_complete`, `classifyDirectEL_sound_complete`), Enhanced Traversal with pre-indexed `FastLocality.LocalityIndex` (`classifyEnhancedWith_sound_complete`, `classifyEnhancedReal_sound_complete`), and verified `SROIQDModel` countermodel seeding (`harvestModelPairs_sound`, `classifyEnhancedStd_sound_complete`).
- Kernel-verified minimal justifications/explanations (`Justification.lean`): `FastLocality` pre-filtering + QuickXplain binary-split shrink + certified minimality sweep + Reiter Hitting-Set Tree enumeration for inconsistency and entailment via `sabrina-query --explain`, `"sabrina-explain-v1"`, and `sabrina-session` `"explain"` (`findOneUnsatJustificationReal_sound`, `findAllUnsatJustificationsReal_sound`, `findOneJustificationReal_sound`, `findAllJustificationsReal_sound`).

## 1.0.0 (2026-11-25)

### Added
- Strict OWL 2 DL validation (`--strict-owl2dl`) covering W3C §11.2 global restrictions (`StrictOWL2DL.lean`) and §5.8.1–§5.8.2 entity declarations and punning (`StrictTyping.lean`).
- Complete Functional-Style Syntax declaration/annotation parsing (`FunctionalSyntax.lean`) and OASIS XML catalog / `--import-dir` import resolution (`ImportCatalog.lean`).
- Unicode 17.0.0 XSD 1.1 regular expression engine (`UnicodeCategories.lean`) and independent standards-correspondence proofs (`StandardsCorrespondence.lean`, `XMLCorrespondence.lean`, `RegexGrammarCorrespondence.lean`).
- Native RDF 1.1 graph, RDF/XML 1.1 and Turtle 1.1 parsers, and W3C OWL 2 RDF-to-Structural mapping with round-trip verification (`RDF/Graph.lean`, `RDF/XMLParser.lean`, `RDF/TurtleParser.lean`, `RDF/OWLMapping.lean`).
- Exact 4-way query entailment across 29 OWL 2 DL axiom forms and existential anonymous-individual queries (`ExtendedQueryDecision.lean`).
- Certified TBox classification (`sabrina-classify-v1`) and ABox realization (`sabrina-realize-v1`) in `Classification.lean`, `sabrina-query`, and `sabrina-session`.
- Hash-indexed $\bot$-locality module extraction (`FastLocality.lean`) proved axiom-set-identical to `Profile.extractBotModule`, wired into `sabrina-query` and cached in `sabrina-session`, with a 350,000-axiom benchmark (`benchmarks/fast-locality/bench_snomed_scale.py`).
- 42-test W3C OWL 2 DL conformance script (`benchmarks/w3c-owl2-conformance/run_w3c_conformance.py`).

### Changed
- Standardized the command-line entry point as `sabrina-query`.
- Updated Lake package versions to `1.0.0`.

## release (initial artifact)

- Initial release accompanying *Cycles at the Edge of Decidability: SABRINA, a Kernel-Verified SROIQ(D) OWL 2 DL Reasoner* (DOI `10.5281/zenodo.24521179`).
