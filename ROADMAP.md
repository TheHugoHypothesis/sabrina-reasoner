# Roadmap

SABRINA is a Lean 4 OWL 2 DL and DL-safe SWRL reasoner. Every Lean module builds with zero `sorry` and only `propext`, `Classical.choice` and `Quot.sound` (`scripts/verify_axioms.py`). Each decision procedure and each certificate checker is proved sound (and the procedures complete) for the inputs it admits. The composition the CLI runs is **not yet** covered by one end-to-end theorem, and a few preprocessing and fallback steps are unproved; see *Verification status*. [ARCHITECTURE.md](ARCHITECTURE.md) describes the layers and the trust boundary; [CHANGELOG.md](CHANGELOG.md) and the git history record what landed and when.

## Where it stands

Classification (`classifyOntologyFastRuntime`) runs, in order:

1. **Parallel EL++ completion** for pure EL++ inputs.
2. **Saturation coupled with tableau** (Steigmiller & Glimm, JAIR 54, 2015). One global saturation over an interned core marks what it cannot settle as critical. Non-critical classes are answered from the saturation, proved sound and complete by the unravelling lemma. Critical classes go to a contention-free parallel per-class tableau search whose answers are certified by `checkLocalModel` (satisfiable) or `checkIntRefute` (unsatisfiable), with 8-way parallel saturation/context certification (`certifySatClosedWithVis`, `certLocalCertCtx`) and O(1) hash-indexed certificate checks. Individuals, data properties, role chains and role characteristics are handled in the same graph.
3. **Saturation alone, then consequence-based Horn-SHIQ** with a kernel-checked canonical model.
4. **Exact per-class tableau fallback** (`Strategy/Pipeline/Runtime.lean`): ⊥-locality modules and the SROIQ(D) tableau, used when an input is outside the coupled fragment (e.g. `owl:real`, `HasKey`, or lowered SWRL rules).

Materialization reduces to one certified call of the coupled classifier when there are no SWRL rules. DL-safe SWRL is handled by grounding, lazy CEGAR, and a proved bounded-successor fragment for value-generating rules. Queries and sessions decide entailments on rule ontologies with a fast CEGAR check whose verified model is cached and patched (see *Query and session performance*).

The source tree is layered, with no upward imports (`scripts/check_layers.py`). No correctness proof depends on what the untrusted search computes (`scripts/check_trust.py`). Search parameters live in one `Strategy` record exposed on the command line, and tracing is proof-neutral (`--trace`, `sabrina-dev`). The toolchain is Lean 4.36.0.

Gates for every change: `lake build`, `lake build SabrinaTests`, `verify_axioms.py`, `check_layers.py`, `check_trust.py`, W3C conformance 42/42, and `scripts/regression_gate.py` (15 structural canaries). Performance is compared against Konclude.

On the 392-ontology base classification benchmark (60 s timeout, 16 workers), SABRINA answers **389/392** ontologies with `lean_verified=true`, covering **100% of Konclude-solvable ontologies** and **100% of the base ORE 2015 sample** (including `ore_ont_1123`, which Konclude times out on and SABRINA proves inconsistent in ~11–15 s). Extending the benchmark with 300 additional stratified ORE 2015 ontologies (up to 10 MB) brings total coverage to **681/692** (**292/300** on the unseen extension). `lean_verified=true` means the answer came from a proved engine or a checked certificate; it does not yet mean the whole pipeline is proved (next section). The official semantics is OWL 2 Direct Semantics with the OWL 2 datatype map (`realDatatypeMap`, every real number in `owl:real`); `real_semantics_certified=true` means the runtime checked that the input is real-free, possibly after unfolding its datatype definitions, so the engines' `datatypeMap` answers hold under it.

## Verification status

### Proved

- **Decision procedures**, each sound and complete for its admitted inputs: the coupled classifier (`classifyCoupled_sound_complete`, under `datatypeMap`); parallel and single-pass EL classification over EL axioms (`classifyParallelELCore_sound_complete`, `classifyELSinglePass_sound_complete`, any datatype map); `classifyDirectEL` (any datatype map); the exact tableau under the Dedekind-cut semantics for `owl:real` (`decideRealOntology_iff`, `realDatatypeMap`); the reference classifiers in `Strategy/Pipeline/Reference.lean`; grounding of DL-safe rules (`groundAllRules_sat_iff`, `decideRealWithSWRL_iff`).
- **Certificate checkers**: `checkModel` (`checkModel_sound`, `checkModel_models`), `checkEvidence`, the closure certifier and `rootOkB`, `checkLocalModel`, `checkIntRefute`, the Horn-SHIQ canonical-model checker, EL proof and model checks, ⊥-module extraction.
- **SWRL fast-check model** (2026-12-10): `findViolatedGroundRules_sound`, `satisfiableWithRules_of_checkModel`, `FastWitness.satisfies_sound`, `FastWitness.satisfiesPatched_sound`: a CEGAR model accepted by `checkModel` with no violated ground instance shows the CEGAR ontology satisfiable with the lazy rules; the cached and one-fact-patched models likewise.
- **Official semantics and its bridge** (2026-12-11): on real-free ontologies (`Ontology.realFree`) `Satisfiable` and `Entails` coincide under `datatypeMap` and `realDatatypeMap` (`satisfiable_real_iff`, `entails_real_iff`). The same holds with real-free DL-safe rules (`SWRL.satisfiableWithRules_real_iff`, `SWRL.entailsWithRules_real_iff`) and for classification results (`HierarchyCorrect.toReal`; `classifyCoupled_real`, `classifyEnhancedStd_real`, `classifyExact_real`, `classifyPureSaturation_real`). The CLI and the session run the check and report `real_semantics_certified`.
- **Built-ins under the official semantics** (2026-12-11): the official semantics of a rule base is `realDatatypeMap` with `realBuiltinSem`, the semantics the guarded grounding, bounded-successor and `decideRealWithSWRL` theorems already use. With a real-free ontology and real-safe rules with built-ins (`SWRL.rulesRealSafeBuiltins`: built-ins only in bodies; a data variable is bound by a body data property atom or as the output of a functional built-in or `swrlb:equal` whose inputs are bound), `datatypeMap` with `stdBuiltinSem` gives the same consistency and entailments (`SWRL.satisfiableWithRules_real_iff_builtins`, `SWRL.entailsWithRules_real_iff_builtins`). The two built-in semantics agree on values of some datatype (`realBuiltinSem_pull`, `stdBuiltinSem_pull`), and functional built-ins output such values (`realBuiltinSem_output`, `stdBuiltinSem_output`). To make this hold, `Interpretation.ofReal` now gives fresh data to every value outside all value spaces (out-of-range floats, invalid dateTimes), not only to irrational witnesses, so that no built-in sees them.
- **Data-safe rules under the official semantics** (2026-12-11): the rule transfer covers *real-safe* rules (`SWRL.rulesRealSafe`): no built-in, real-free class and data range atoms, no `owl:topDataProperty` atom, and every data variable bound by a body data property atom. A bound variable can only take a value of a data property, which the simulation matches, so `SWRL.satisfiableWithRules_real_iff` and `SWRL.entailsWithRules_real_iff` now take this condition (`satisfiesDLSafeRule_sim`; real-free rules are real-safe, `rulesRealSafe_of_realFree`).
- **Datatype definitions under the official semantics** (2026-12-11): an ontology without rules whose unfolding (`unfoldOntology`) is real-free is covered (`Ontology.realFreeUnfolded`; `satisfiable_real_iff'`, `entails_real_iff'` with `Ontology.queryRealFree` for the query, `HierarchyCorrect.toReal'`). It rests on `unfoldOntology_entails_iff_with`: entailment is preserved by unfolding the ontology and the query, under any datatype map. The classifier corollaries, `fastConsistencyCheck_sound` and the runtime classifier and realizer theorems now take this weaker condition.
- **`fastConsistencyCheck`** (2026-12-11): on real-free inputs every answer decides satisfiability under `realDatatypeMap` (`fastConsistencyCheck_sound`; `fastConsistencyCheck_sound_datatypeMap` for `datatypeMap`). Each branch has its own theorem:
  - the SROIQ(D) tableau on the normalized problem (`tableauBranch_sound`, via `normalizeWithDefs_root`);
  - the EL++ engine on `normalizeEL o`, under any datatype map (`elBranch_sound`). It rests on `normalizeEL_sat_iff`: satisfiability of the normalized axioms equals satisfiability of the input. The proof interprets each auxiliary name by the subexpression or role path it abbreviates. That needs the auxiliary names to be fresh, which `normalizeEL` now checks at runtime (`auxNamesFresh`, linear: 7–12 ms on uberon-base, hp-base and mondo-base, 81 ms on go-plus with 283k axioms; it always held);
  - the counter-problem path for `existsWitnessAxiom e :: base` (`counterBranch_sound`, via `normalizeWithDefs_witness_sat_iff`);
  - `decideRealOntology?` (`decideRealOntology_iff`).
  
  The classifier and realizer theorems now need the solver to be exact only on the ontologies they query (`SolvesQueriesOf`, `classifyOntologyWith_sound_complete_on`, `realizeOntologyWith_sound_complete_on`), so the runtime classifier and realizer are proved on real-free inputs (`classifyOntologyRuntime_sound_complete`, `realizeOntologyRuntime_sound_complete`).
- **Worker invariance** of the runtime classifier, realizer and Horn-SHIQ (`classifyOntologyFastRuntime_nonEL_workers_eq`, `realizeFromHierarchyRuntime_workers_eq`, `classifyHornCB_workers_eq`).

### Not yet proved

1. **No end-to-end theorem for the fast runtime pipeline.** `classifyOntologyFastRuntime` (used by `--classify`, consistency, realization and queries) composes proved engines but has no soundness theorem of its own. (`classifyOntologyRuntime` and `realizeOntologyRuntime`, built on `fastConsistencyCheck`, are now proved on real-free inputs.)
2. **`normalizeEL` before parallel EL classification.** `normalizeEL_sat_iff` covers satisfiability. Classification over the normalized axioms also needs subsumptions between input names to carry over: the same model constructions give it, but the theorem is not yet stated.
3. **`fastConsistencyCheck` on inputs that are not real-free.** There the tableau and EL answers are exact under `datatypeMap` only, and the tableau branch on `owl:real` problems relies on `encodeWiderData_symbolic_real_iff`, which needs `encodeWiderData` to succeed; the guard `needsExactDataSolverFirst` assumes this without checking it. Its consumers (`classifyTableauFallback`, materialization, explanations, query answering, the SWRL fast check) can now use `fastConsistencyCheck_sound` on real-free inputs, but their own theorems are not yet stated.
4. **Horn-SHIQ and pure saturation in the pipeline**: component theorems exist (`runHornCB_subs_sound`, `runHornCB_unsats_sound`, `checkCBCanonicalModel_sound`, `classifyPureSaturation_sound_complete`); it is unconfirmed that `classifyHornCB` and `analyzeSaturation(...).pureHierarchy?`, as called by the pipeline, are covered.
5. **Inputs that are not real-free.** The bridge to the official semantics covers real-free inputs, and inputs without rules that are real-free after unfolding datatype definitions: 1426 of the 1428 benchmark files under 5 MB, FPSO-BS among them (recounted 2026-12-11 over all of `benchmarks/`, dropping SQWRL queries as the runtime does; the earlier "1416 of 1425" used a different file set). The 2 left are `ore_ont_10860` (SWRLTab class variables, unbound under the DL-safe profile) and `ore_ont_9240` (an `owl:real` atom). Not yet covered: `owl:real` atoms, other uses of `owl:topDataProperty`, rules with unbound data variables or built-ins in heads, and datatype definitions together with rules. There a verified answer is exact under `datatypeMap` only, and the response says `real_semantics_certified: false`.
6. **SWRL fast check end to end** (`decideWithSWRLFastWitness?`): the step from the CEGAR ontology and lazy rules back to the input is unproved — `groundConcreteRules` (rules with data variables or built-ins; distinct from the proved `groundAllRules`), the static `encodeUnaryRule` / `encodeDLSafeRule` / `encodeGroundRuleSmart` steps (lemmas exist, not assembled), the guarded fallback encoding, and wiring in `fastConsistencyCheck_sound` for its `fastConsistencyCheck` calls. The CEGAR model theorems are under `datatypeMap`. Real-safe rules, built-ins included, now transfer (`SWRL.satisfiableWithRules_real_iff_builtins`).
7. **Query answering**: `entailsBySWRLFast?`, the witness-assertion reduction for class-level queries (`not_entailsWithRules_of_witnessAssertion` is proved, the routing is not), and restricted classification for named subsumptions inherit items 1–6.

No wrong answer is known: the benchmark agrees with Konclude wherever Konclude answers, W3C conformance passes 42/42, and the 90-query FPSO-BS replay matches every verdict. These items are missing proofs, not known bugs.

## Next steps

### A. Verification: make the pipeline's guarantee end to end (highest priority)

1. **Official semantics and a checked bridge: done for real-free inputs and datatype definitions** (2026-12-11; see *Proved*).
   - Measured first. The candidate guard, `encodeWiderData` succeeding, cost 11 ms on `ore_ont_10425` (8227 data assertions) and 189–208 ms on FPSO-BS, and it fails on `qudt-owl` (3574 literals of user-defined datatypes).
   - The chosen check, `Ontology.realFree`, is syntactic: 0–1 ms on those inputs, 9 ms on 344k axioms.
   - Remaining, in order:
     - (a) ~~datatype definitions~~: done (`Ontology.realFreeUnfolded`). The unfolded check costs at most 4 ms per corpus file and runs only when `realFree` fails; it certifies `ore_ont_15682` (23 definitions). With rules, definitions still need a rule-level transfer.
     - (b) `owl:real` atoms: a problem-level transfer through `encodeWiderData_symbolic_real_iff` and `normalizeWithDefs_satisfiable_iff_models`, guarded by the encoding.
     - (c) ~~rules with data variables~~: done for data-safe rules (`SWRL.rulesRealSafe`). It certifies no extra corpus file: the 7 rule files left all use built-ins, so (d) is what moves the count.
     - (d) ~~built-ins~~: done (`SWRL.rulesRealSafeBuiltins`), with `realBuiltinSem` as the official built-in semantics. It certifies `ore_ont_13129`, `15753`, `15993` and `714`.
2. **`fastConsistencyCheck` soundness: done for real-free inputs** (2026-12-11; see *Proved*). The EL model and `decideELConsistency` are generic in the datatype map (`decideELConsistency_sound_with`), `normalizeEL` is proved, the tableau and counter-problem branches are lifted by the bridge, and the runtime classifier and realizer follow. Remaining: state the theorems of its consumers (explanations, materialization, the SWRL fallbacks), and the subsumption form of `normalizeEL` for parallel EL.
3. **`classifyTableauFallback` soundness** from item 2 plus the existing `decidesSubsumption_iff` and ⊥-module theorems.
4. **One theorem for `classifyOntologyFastRuntime`** (and `realizeOntologyRuntime`, `consistencyFastRuntime`) composing the per-engine theorems; confirm or add the Horn-SHIQ and pure-saturation links.
5. **SWRL fast check end to end**: a theorem for `groundConcreteRules`, assembly of the static encoding lemmas, the `datatypeMap` → `realDatatypeMap` model transfer for the CEGAR model, then `decideWithSWRLFastWitness?` and `entailsBySWRLFast?`.
6. **Certified saturation (later).** Make the global saturation emit its derivation for a Kernel checker, so it can change without re-proving soundness and an unproved fast saturation becomes possible.

### B. Query and session performance for agent workloads

An agent answering competency questions sends many small queries against one ontology. On the FPSO-BS ontology (FPEO + IOF + BFO + UO + O3PO through a catalog, SROIQ(D), 7,578 TBox axioms, 4 DL-safe SWRL rules), 36 CQs made 486 `owl_query` calls averaging **7.6 s** each before this work; one-shot queries now take 1–8 s and session queries ~1 s (0.2 s when the patched model decides). Done since v1.4.0 is listed in the changelog. Next, in order:

1. **DRed beyond EL++: RL/SWRL lower bound.** Today DRed (`Services/ABox/IncrementalABox.lean`: `checkABoxProof_sound`, `checkABoxProof_mono_add`, `checkABoxProof_retract_preserve`) runs only for EL++ TBoxes without rules. Generalise it to OWL 2 RL-style rules (subclass, subproperty, domain and range, inverse, symmetric, transitive, property chains, `hasValue`, `someValuesFrom` on the left, `allValuesFrom` on the right, disjointness and negative assertions for clashes) plus the DL-safe SWRL rules, with one soundness theorem per rule, so a derived fact is a certified `ENTAILED` and a derived clash a certified `INCONSISTENT` (PAGOdA-style lower/upper bounds).
2. **Session routing.** Lower bound → `ENTAILED`; cached model (done) → not entailed, and the patched model often separates `REFUTED` from `INDEPENDENT`; full reasoning only otherwise.
3. **Fast entailed class-level queries.** Concluding `ENTAILED` from the witness form needs the converse lemma (redefine a fresh role `r := {(a, x)}` without changing any axiom or rule: role-update invariance via `restrictToSig`, plus a hypothesis that built-in semantics ignores object properties). Removes the last >25 s query (`ThreePhaseSeparator ⊑ GasLiquidSeparator`).
4. **Broader patching.** Add told superclasses when flipping a class assertion, flip data-property assertions, and reuse models found by earlier searches.
5. **Small ABoxes.** With ≤ 8 named individuals the fast check's `ObjectOneOf` encoding stalls on inconsistent consistency requests.

### C. Classification performance

1. **Tableau data-range caching.** Profiles of the slow paths are dominated by re-decoding literals and facets (`intFacetBounds`, `foldIntFacetBounds`, `decodeLiteral`, `findDatatype`). Cache compiled facet bounds and decoded literals per branch or problem. Also helps the timeouts below.
2. **The 6 extended-sample timeouts Konclude solves** (`ore_ont_7668`, `ore_ont_16708`, `ore_ont_9540`, `ore_ont_9577`, `ore_ont_16853`, `ore_ont_14012`). Investigation on branch `wip/classification-timeouts` (needs a rebase onto Lean 4.36).
3. **`ore_ont_3726`** (`UNSUPPORTED`, Konclude solves).
4. **Large role-chain / multi-ontology merges (`uberon-ext.owl`, `go-plus.owl`).** Konclude also times out. Bit-packed chain-universal BFS and lazy chain-existential propagation removed the earlier CPU bottlenecks; the remaining challenge is shared-model coverage and per-class search across tens of thousands of chain-critical nodes.
5. **Disjunction- and hub-collision-heavy inputs (`pato.owl`).** Konclude also times out. ~9,869 critical classes after saturation; mutually incompatible shared hubs collapse `buildSharedLocalModel` coverage to ~8.5%.

### D. Later tracks

- **Decomposition:** classify independent parts on separate workers and prove that the merged hierarchy equals the whole ontology's.
- **Checkpointing:** persist the saturation graph and checked evidence, and re-verify on resume.
- **ABox abstraction:** collapse equivalent individuals into summary nodes, refined on clashes.
- **Value-generating SWRL rules** outside the admitted bounded-successor fragment (e.g. list-index arithmetic) still use the grounding limits.

## Known issues

- The guarantee gaps in *Verification status*.
- 3 base-corpus classification timeouts at 60 s (`pato.owl`, `uberon-ext.owl`, `go-plus.owl`; Konclude also times out).
- Extended sample: 6 timeouts (Konclude solves all 6) and 2 `UNSUPPORTED` (`ore_ont_3726`, Konclude solves; `ore_ont_10860`, a SWRLTab built-in under `dl-safe`, Konclude also fails).
- Entailed class-level queries with rules can exceed 25 s.
- Lean 4.36's `grind` emitted an ill-typed proof term in `Termination/Unraveling.lean` (rejected by the kernel); replaced by an explicit case split. Not yet reported upstream.
