# Changelog

## Unreleased (since v1.4.0)

Lean 4.36.0, the last Konclude-solvable base-corpus failures closed, selectable DL and SWRL profiles, fast DL-safe SWRL entailment for agent workloads with a cached and patched verified model, and proofs for the SWRL ground-rule check. An audit also found that the runtime pipeline has no end-to-end theorem; ROADMAP *Verification status* lists every gap.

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
- Kernel-verified inert head-object-property rule elimination (`dropInertHeadObjPropRules`) and custom/uninterpreted datatype sandwich (`CustomDatatypeSandwich.lean`) (`f8f2737`).
- `scripts/regression_gate.py`: 15 structural canaries with wall-time and RSS budgets (`cff7d3c`).

### Changed

- Lean 4.35.0 → 4.36.0 (`b92a98d`). `withPtrEqDecEq` takes `withPtrEq` explicitly; the polymorphic `sameList` in `Search/Transitions.lean` became a call-site macro, since 4.36 refuses `withPtrEq` at a type variable. Classification and query times are unchanged within noise.
- `findViolatedGroundRules` rewritten as small recursive functions (`groundBodyStatus`, `groundHeadStatus`, `checkGroundRule`, `scanInstances`, `scanRules`) with identical results and batching; the 90-query FPSO-BS replay matches every verdict.
- Performance (`09f737e`–`2f2235f`): role-chain saturation and path facts, coupled certification, SAT search and UNSAT proving on large role-chain ontologies; `SharedModel` and `SatState` hot loops without array/HashSet cloning, bit-packed `visFlat`, flattened Step 6b/9 local-witness sets with dead-end fast paths; ParallelEL normalization dedup (`ore_ont_14607` OOM → 1.87 s); O(N) wider-data encoding and HashSet-indexed DataCSP (`ore_ont_10425` 60 s → 4.2 s); critical-ABox label queue fixes (`ore_ont_3077` 60 s → 21.7 s).
- Coupled classifier: Priority 4 `unsupTBox` closure and a fast ABox refutation probe guarded to isolated ABoxes (`c4c1133`, `44b4ac7`), proving `ore_ont_1123` inconsistent in ~11 s (Konclude times out); `hubSatNodes` restricted to slice-hub ontologies (`553bfe3`).

### Fixed

- All Konclude-solvable failures on the 392-ontology base corpus (`ore_ont_14607`, `ore_ont_10425`, `ore_ont_15063`, `ore_ont_3077`, `qudt-owl`) (`f8f2737`): 389/392 verified. Extended ORE sample: 681/692 (292/300 unseen).
- 12 ORE regressions, with size-free guards (`cff7d3c`).
- Lean 4.36's `grind` produced an ill-typed proof term in `Termination/Unraveling.lean` (the kernel rejected it); replaced by an explicit case split.

### Known gaps (see ROADMAP *Verification status*)

- No end-to-end theorem for `classifyOntologyFastRuntime` / `realizeOntologyRuntime`; `normalizeEL` and `fastConsistencyCheck` are unproved; engines are proved under two semantics (`datatypeMap`, `realDatatypeMap`) without a checked bridge; the SWRL fast check is proved only from the CEGAR ontology onward.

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
