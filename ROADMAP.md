# Roadmap

SABRINA is a Lean 4 OWL 2 DL and DL-safe SWRL reasoner. Every module builds with zero `sorry` and only `propext`, `Classical.choice` and `Quot.sound` (`scripts/verify_axioms.py`). [ARCHITECTURE.md](ARCHITECTURE.md) describes the layers and the trust boundary; [CHANGELOG.md](CHANGELOG.md) records what landed and when.

## Where it stands (v1.4.5)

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
| Materialization | `materializeOntologyRuntime_sound` | real-free inputs |
| SWRL consistency, queries, rule-aware restricted classification | `decideWithSWRLFastWitness_sound`, `entailsFast_sound`, `classifyWithRulesV_correct` | real-free ontology, real-safe rules with body built-ins, exact concrete grounding |

The runtime checks behind these conditions cost at most a few milliseconds and run once per document. Worker counts never change answers (`*_workers_eq`).

**Benchmarks** (60 s, 16 workers): 389/392 on the base classification corpus (every Konclude-solvable ontology, plus `ore_ont_1123`, which Konclude times out on), and 681/692 with 300 extra stratified ORE 2015 ontologies. Of the 1428 benchmark files under 5 MB, 1427 pass the semantics check and 1425 are fully certified (`ore_ont_714` and `ore_ont_15993` fail the grounding-exactness check; `ore_ont_10860` uses SWRLTab class variables). No wrong answer is known: results agree with Konclude wherever it answers, and the 90-query FPSO-BS replay matches every verdict.

**Gates for every change:** `lake build`, `lake build SabrinaTests`, `verify_axioms.py`, `check_layers.py`, `check_trust.py`, W3C conformance 44/44, and `regression_gate.py` (15 canaries). Performance is compared against Konclude.

## Open gaps in the guarantee

These are missing proofs, not known bugs. In each case a verified answer is exact under `datatypeMap`, and the response says `real_semantics_certified: false`.

1. **Materialization with `owl:real` atoms.** The checked ABox closure (`ClosureCheck.CSound`) is proved for `datatypeMap` models only; generalizing it means reworking its data-value lemmas.
2. **Complex queries on `owl:real` ontologies** answered by the EL, bounded-tableau or grounding routes.
3. **Rules beyond the certified fragment:** `owl:real` atoms or datatype definitions together with rules, unbound data variables, built-ins in heads, temporal built-ins, and concrete grounding when an axiom can force an unasserted value (`SWRL.concreteDataClosed`). The exact tableau is sound and complete under the Direct Semantics on whatever it receives; the gap is in the reduction before it. DL-safe object variables range over the finitely many named individuals, so grounding them is exact (`groundAllRules_sat_iff`, `decideRealWithSWRL_iff`), but data variables range over every data value, and concrete grounding tries only the literals the input mentions. When `SWRL.concreteGroundingExact` fails, a value forced by a restriction (`DataSomeValuesFrom(age [>= 30])` with no asserted age) is never tried, so the grounded ontology handed to the tableau can differ from the input (W3C `SWRL-001`); the answer is returned with `lean_verified: false` and `swrl_grounding_exact: false`. Corpus: `ore_ont_714`, `ore_ont_15993`.
4. **Unrestricted `--classify` on rule ontologies** (restricted classification is proved).

## Next steps

### A. Query and session speed for agent workloads (priority)

On FPSO-BS (FPEO + IOF + BFO + UO + O3PO, SROIQ(D), 7,578 TBox axioms, 4 SWRL rules), session queries take ~1 s (0.2 s when the patched model decides; 0.02 s for TBox-entailed subsumptions), down from 7.6 s on average.

1. **Session routing.** Answer from a proved lower bound or the cached model first; run full reasoning only otherwise.
2. **Entailed class-level queries that need the ABox or the rules.** The witness refutation explores the whole ABox; complex class expressions too.
3. **DRed beyond EL++.** Incremental retraction (`IncrementalABox.lean`) runs only for EL++ without rules. Extend it to OWL 2 RL-style rules plus DL-safe SWRL, one soundness theorem per rule, giving certified `ENTAILED` / `INCONSISTENT` lower bounds.
4. **Broader patching.** Add told superclasses when flipping a class assertion, flip data assertions, and reuse earlier models.
5. **Small ABoxes.** With ≤ 8 named individuals the fast check's `ObjectOneOf` encoding stalls on inconsistent consistency requests.
6. **Large ABoxes in classification, realization and materialization.** FPSO-BS (734 individuals) now classifies in 14 s, realizes in 21 s and materializes in 22 s, against 0.8 s for Konclude. Most of it is the critical-ABox phase: parallel seeds that find no model (2.5 s), three search rounds that each restart from scratch as roots grow (reuse the previous round), and grafting and certifying the model (3 s). Realization adds a second pass over the individuals after classification.

### B. Classification speed

1. **Tableau data-range caching.** Slow-path profiles are dominated by re-decoding literals and facets (`intFacetBounds`, `decodeLiteral`, `findDatatype`); cache them per branch or problem.
2. **The 6 extended-sample timeouts Konclude solves** (`ore_ont_7668`, `16708`, `9540`, `9577`, `16853`, `14012`; branch `wip/classification-timeouts`, needs a rebase onto Lean 4.36) and `ore_ont_3726` (`UNSUPPORTED`).
3. **`pato`, `uberon-ext`, `go-plus`** (Konclude also times out): shared-model coverage on hub collisions and tens of thousands of chain-critical nodes.

### C. Verification

1. **Symbolic data variables in rules** (closes most of gap 3, and the only place an unverified answer can differ from the official semantics). Instead of enumerating candidate literals, encode each body-only data comparison (`swrlb:greaterThan(?a, 30)`, …) as a data-range constraint on the data property that binds the variable, and let the tableau's datatype solver choose the values, as the bounded-successor fragment does for objects. Prove it equisatisfiable under `realDatatypeMap` and `realBuiltinSem`. Value-generating built-ins in heads stay outside (undecidable in general).
2. The other open gaps, in order of value: complex-query routes (2), then materialization (1).
3. **Certified saturation.** Make the global saturation emit its derivation for a Kernel checker, so it can change without re-proving soundness.

### D. Later

- **Decomposition:** classify independent parts on separate workers, with a theorem that the merged hierarchy is the whole ontology's.
- **Checkpointing:** persist the saturation graph and checked evidence; re-verify on resume.
- **ABox abstraction:** summary nodes for equivalent individuals, refined on clashes.
- **Value-generating SWRL rules** outside the bounded-successor fragment (e.g. list-index arithmetic).

## Known issues

- 3 base-corpus timeouts at 60 s (`pato`, `uberon-ext`, `go-plus`; Konclude also times out).
- Extended sample: 6 timeouts (Konclude solves all) and 2 `UNSUPPORTED` (`ore_ont_3726`, Konclude solves; `ore_ont_10860`, a SWRLTab built-in under `dl-safe`, Konclude also fails).
- Lean 4.36's `grind` emitted an ill-typed proof term in `Termination/Unraveling.lean` (the kernel rejected it); replaced by an explicit case split. Not yet reported upstream.
