# Roadmap

SABRINA is a Lean 4 OWL 2 DL and DL-safe SWRL reasoner. Every module builds with zero `sorry` and only `propext`, `Classical.choice` and `Quot.sound` (`scripts/verify_axioms.py`). [ARCHITECTURE.md](ARCHITECTURE.md) describes the layers and the trust boundary; [CHANGELOG.md](CHANGELOG.md) records what landed and when.

## Where it stands (v1.4.6)

**Pipeline.** Classification (`classifyOntologyFastRuntime`) tries, in order: parallel EL++ completion; global saturation coupled with a certified per-class tableau (Steigmiller & Glimm, JAIR 54, 2015); saturation alone, then consequence-based Horn-SHIQ; and the exact per-class SROIQ(D) tableau on ⊥-modules as the complete fallback. Materialization is one certified call of the coupled classifier when there are no rules. DL-safe SWRL is handled by grounding, lazy CEGAR and a proved bounded-successor fragment. Queries and sessions on rule ontologies use a fast CEGAR check whose verified model is cached and patched.

**Official semantics.** OWL 2 Direct Semantics with the OWL 2 datatype map, every real number in `owl:real` (`realDatatypeMap`, with `realBuiltinSem` for built-ins). Each response carries two flags:

- `lean_verified`: the answer came from a proved engine or a checked certificate. When a check the proofs need fails, the answer is still returned with `lean_verified: false`; no input loses its answer to a proof check.
- `real_semantics_certified`: a theorem states the answer under the official semantics, not only under the engines' internal `datatypeMap`.

**End-to-end theorems** (exact under the official semantics):

| Service | Theorem | Inputs covered |
|---|---|---|
| Consistency check used everywhere | `fastConsistencyCheck_exact` | every input |
| Explanations | `explainInconsistencyRuntime_sound`, `explainEntailmentRuntime_sound` | every rule-free input |
| Extended and real/wider entailment queries | `classifyExtendedQuery_fast_exact`, `decideReal*Query_sound` | every rule-free input |
| Classification, consistency, realization, named queries | `classifyOntologyFastWithModelRuntime_correct`, `consistencyFastRuntime_correct`, `realizeFromHierarchyWithModelRuntime_correct` | the two datatype maps agree (`RealAgree`): real-free, real-free after unfolding datatype definitions, or a successful wider data encoding |
| Materialization | `materializeOntologyRuntime_sound` | `RealAgree` inputs (real-free, real-free after unfolding definitions, or successful wider data encoding) |
| SWRL consistency, queries, rule-aware restricted classification | `decideWithSWRLFastWitness_sound`, `entailsFast_sound`, `entailsFastDataCegar_sound`, `classifyWithRulesV_correct` | real-free ontology, real-safe rules with body built-ins, exact concrete grounding or certified data-value CEGAR (`DataModelCheck`) |

The runtime checks behind these conditions cost at most a few milliseconds and run once per document. Worker counts never change answers (`*_workers_eq`).

**Benchmarks** (60 s, 16 workers): 389/392 on the base classification corpus (every Konclude-solvable ontology, plus `ore_ont_1123`, which Konclude times out on), and 688/692 with 300 extra stratified ORE 2015 ontologies (all 6 extended-sample timeouts solved). Of the 1428 benchmark files under 5 MB, 1427 pass the semantics check and 1427 are fully certified (`ore_ont_714` and `ore_ont_15993` are now certified via data-value SWRL CEGAR; only `ore_ont_10860` uses SWRLTab class variables under `dl-safe`). No wrong answer is known: results agree with Konclude wherever it answers, and the 90-query FPSO-BS replay matches every verdict.

**Gates for every change:** `lake build`, `lake build SabrinaTests`, `verify_axioms.py`, `check_layers.py`, `check_trust.py`, W3C conformance 44/44, and `regression_gate.py` (15 canaries). Performance is compared against Konclude.

## Open gaps in the guarantee

These are missing proofs, not known bugs. In each case a verified answer is exact under `datatypeMap`, and the response says `real_semantics_certified: false`.

1. **Inputs whose wider data encoding fails** (e.g., irrational `owl:real` facet bounds) on engine-routed complex queries and materialization.
2. **Rules beyond the certified fragment:** `owl:real` atoms or datatype definitions together with rules, unbound data variables, built-ins in heads, temporal built-ins, and unbounded value generation (e.g., non-functional `swrlb:add` chains). Forced non-local data variables (joins, two-variable comparisons, head copies, dense ranges, and bounded list-index arithmetic such as `ore_ont_714` and `ore_ont_15993`) are now certified via data-value CEGAR with per-instance symbolic roll-up (`DataModelCheck`).
3. **Unrestricted `--classify` on rule ontologies** (restricted classification is proved).

## Next steps

### A. Query and session speed for agent workloads (completed)

1. **Session routing (done).** `SessionMain.lean`: lazy `prepared` closure (`ensurePrepared`), eliminated duplicate `decideWithSWRLFast?` and eager rule lowering in `handleQuery`, added `isOntologyInconsistentBySat` precheck and open-data-source `DataCegar` routing (`decideWithSWRLDataCegar?` / `entailsFastDataCegar?` with `consistentByDataCegar`), cached fallback consistency verdicts, and passed query classes to `activeOntWithRules`.
2. **Entailed class-level queries (done).** Extended `tboxEntails` (`RuleClassify.lean` / `RuleClassifySound.lean`) to `EquivalentClasses`, `DisjointClasses`, and complex class expressions via `fastConsistencyCheck_exact` on the TBox ⊥-module; added witness-pool shortcut and inert head-object-property rule pruning (`dropInertHeadObjPropRules_sat_iff`) on the `existsWitnessAxiom` branch in `FastQuery.lean`.
3. **DRed beyond EL++ (done).** Persisted adjacency indices and added local neighbor re-derivation in `IncrementalABox.lean`; added kernel-verified OWL 2 RL + DL-safe SWRL incremental DRed engine (`Services/ABox/IncrementalRL.lean`: `RLProof`, `checkRLProof_sound`, `_entails`, `_inconsistent`, `_mono`, `_retract_preserve`, `RLDRedState`) wired into `sabrina-session` (`rl-incremental` mode) as a certified `ENTAILED` / `INCONSISTENT` lower bound.
4. **Broader patching & witness pool (done).** `patchModel` (`DataAndCEGAR.lean`) closes class assertions upward/downward along told `SubClassOf`/`EquivalentClasses` and patches `.dataAssertion`/`.negativeDataAssertion` along told `SubDataPropertyOf`/`EquivalentDataProperties` (`FastWitness.satisfiesPatched_sound`); `FastQuery.lean` (`entailsFastPool?` / `entailsFastPool_sound`) and `SessionMain.lean` retain a pool of up to 8 verified `FastWitness`es across queries.
5. **Small ABoxes (done).** Lowered lazy-CEGAR and auxiliary-guard thresholds from `> 8` to `> 1` named individuals across `DataAndCEGAR.lean`, `FastCheckSound.lean`, `RuleClassifySound.lean`, and `FastQuery.lean` (5-individual inconsistent SWRL check now decides in 4 ms, certified).
6. **Large ABoxes in classification, realization and materialization (done).** Hoisted `ban`, `critNomRoot`, `init_s`, and `seedCritNomEdges` across budget-escalation levels in `SatSearch.lean` (`buildCritABoxModel`); `coupledCritABoxSeeds` certifies only the first succeeding seed instead of certifying every parallel seed; `coupledSolveWithBase` reuses `sctx0` from `coupledResolveCritABox` (`ore_ont_3133` canary 13.86 s → **11.90 s**; regression gate 15/15 in 36.2 s).

### B. Classification speed (in progress)

1. **Tableau data-range caching (done).** Precompiled `compileCheckValue` (`Datatypes.lean`), `CompiledAtom`/`PreAtom` + `@[csimp]` fast `samplePartitionFast` & `prunedExactPartitionsFast` (`DataRangeExact.lean`), `CompiledDataRange`, `checkDataAdmissibleCompiled`, `solveLowersCompiled`, and single-pool `lowerRoomCompiled` pre-check in `solveDataCSPFast` (`DataCSP.lean`). Cut `ore_ont_6333`, `15682`, `13859`, and the `10425`/`11126`/`16632` watchlist by 2–3× with zero regressions.
2. **Extended-sample timeouts (done; 6 of 6 timeouts + `ore_ont_3726` solved):**
   - **Done:** Certified partial coupled-result handoff (`classifyCoupledOrSeed` + `classifyCoupledOrSeed_sound` in `CoupledClassifier.lean`, wired into `Runtime.lean`/`FastRuntimeSound.lean`), rebased `wip/classification-timeouts` search fixes (`dataSomeClash`, `hasUnsolvedDataLabel` per-branch skip, `modelViolatedGCI` + `gciSplitAt`, tableau trace points), per-role simple-role `aboxNegObj` certification (`Spec.lean`/`ModelTheorem.lean`/`CertifySatClosed.lean`) + `negObjByRole` in `SatState.lean`, `baseRefs` active base-node witness harvesting and `coupledSolveAndVerifyWithFallback` stacked-base retry in `CoupledClassifier.lean`, `UnsatProof.lean` second-pass chain-aware UNSAT fallback (`maxAnonNodes = 384`, `chainRelRoles`, `chainFirst`), all-node Priority 0.5 (`maxMerge`, nominal-`.max` expansion, violated-`.max` disjunctions, `minEdgeHit`), `diffIndByNom`/`negObjByRole` in `immClashes`, `LogTables.toldWithIdx` in `Engines/Saturation/Graph.lean`, in-place `SatCheck.addLabel`, crit-only `satTransferOpen`, `dataAnteByProp` + `dataSupersMap` indexing, `ObjectOneOf` pigeonhole + absorb-prefix contrapositive + `coupledRetryAltBases` (batched alternate critical-ABox base retry, with `coupledRetryAltBases_spec`), `stPredSet` forward deactivation in `toLocalGraphWithOverrides`, and large-ABox `PState.nomNodes`/budget caps.
   - **Solved (all 6/6):** `ore_ont_16708` (**0.31 s**, was >60 s), `ore_ont_7668` / Wine (**0.11 s**, was >60 s; proves `SauvignonBlanc ≡ Semillon` via `ChateauDYchemSauterne` + `Meritage`), `ore_ont_14012` (**26.6 s**, was >60 s; 6,688 classes, 71,180 subsumptions), `ore_ont_16853` (**36.4 s**, was >60 s; 11,060 individuals), `ore_ont_9540` (**41.6 s**, was >60 s; 50 classes, 121 subsumptions), `ore_ont_9577` / COSMO (**49.7 s**, was >60 s; 7,781 classes, 192,545 subsumptions), and `ore_ont_3726` (178 classes, `ignored_sqwrl_queries: 4`).
3. **`pato`, `uberon-ext`, `go-plus`** (Konclude also times out): saturation `PathConsequences` explosion on thousands of role-absorbed chain-affected universals (`univ_aff`: 3.2k–11k+) and shared-model coverage on hub collisions.

### C. Verification (completed)

1. **Symbolic data variables in rules (done).** Data-value model checking (`Services/Rules/SWRLReduction/DataModelCheck.lean`) + per-instance symbolic roll-up in CEGAR (`decideWithSWRLDataCegar?`, `entailsFastDataCegar?`). All non-local data-variable probes (joins, two-variable comparisons, head copies, arithmetic, dense ranges) and corpus files `ore_ont_714` / `ore_ont_15993` are now certified (`lean_verified: true`, `real_semantics_certified: true`, `swrl_grounding_exact: true`).
2. **`owl:real` complex queries and materialization (done).** Complex queries certified via `entails_real_iff_of_branches_wider` in `ExtendedQueryDecision.lean` + `withQueryRealSemantics`; `ClosureCheck.lean` lifted to `realDatatypeMap` and `materializeOntologyRuntime_sound` restated under `RealAgree o`.
3. **Certified saturation (done).** Global saturation moved to untrusted Layer 4 (`Engines/Saturation/Graph.lean`) emitting `SatCheck.SatStep` derivation logs checked by `Kernel/SatCheck.lean` (`checkSatLog_sound`, `checkSatStateMatches_sound`, `checkABoxInconsistent_sound`). ~7,700 lines of `Kernel/SaturationSoundness/*` proofs retired; `check_trust.py` enforces `Sabrina.Engines.Saturation` in `CERTIFIED_ENGINE_MODULES`.

### D. Later

- **Decomposition:** classify independent parts on separate workers, with a theorem that the merged hierarchy is the whole ontology's.
- **Checkpointing:** persist the saturation graph and checked evidence; re-verify on resume.
- **ABox abstraction:** summary nodes for equivalent individuals, refined on clashes.
- **Value-generating SWRL rules** outside the bounded-successor fragment (e.g. list-index arithmetic).

## Known issues

- 3 base-corpus timeouts at 60 s (`pato`, `uberon-ext`, `go-plus`; Konclude also times out).
- Extended sample: 0 remaining timeouts (all 6 solved: `ore_ont_16708` 0.31 s, `ore_ont_7668` 0.11 s, `ore_ont_14012` 26.6 s, `ore_ont_16853` 36.4 s, `ore_ont_9540` 41.6 s, `ore_ont_9577` / COSMO 49.7 s; `ore_ont_3726` classifies cleanly) and 1 `UNSUPPORTED` (`ore_ont_10860`, a SWRLTab built-in under `dl-safe`, Konclude also fails).
- Lean 4.36's `grind` emitted an ill-typed proof term in `Termination/Unraveling.lean` (the kernel rejected it); replaced by an explicit case split. Not yet reported upstream.
