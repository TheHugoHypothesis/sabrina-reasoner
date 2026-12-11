# Roadmap

SABRINA is a Lean 4 OWL 2 DL reasoner. Every Lean module builds with zero `sorry` and only `propext`, `Classical.choice` and `Quot.sound` (`scripts/verify_axioms.py`), and every answer is either computed by proved code or certified by a proved checker. [ARCHITECTURE.md](ARCHITECTURE.md) describes the layers and the trust boundary; [CHANGELOG.md](CHANGELOG.md) and the git history record what landed and when.

## Where it stands

Classification runs, in order:

1. **Parallel EL++ completion** for pure EL++ inputs.
2. **Saturation coupled with tableau** (Steigmiller & Glimm, JAIR 54, 2015). One global saturation over an interned core marks what it cannot settle as critical. Non-critical classes are answered from the saturation, proved sound and complete by the unravelling lemma. Critical classes go to a contention-free parallel per-class tableau search whose answers are certified by `checkLocalModel` (satisfiable) or `checkIntRefute` (unsatisfiable), with 8-way parallel saturation/context certification (`certifySatClosedWithVis`, `certLocalCertCtx`) and O(1) hash-indexed certificate checks. Individuals, data properties, role chains and role characteristics are handled in the same graph.
3. **Saturation alone, then consequence-based Horn-SHIQ** with a kernel-checked canonical model.
4. **Exact per-class tableau fallback** (`Strategy/Pipeline/Runtime.lean`): ⊥-locality modules and the proved SROIQ(D) tableau, used only when an input is outside the coupled fragment (e.g. `owl:real`, `HasKey`, or lowered SWRL rules). The legacy v1 pair pipeline (`Engines/CompletionGraph/` and the pair-queue machinery in `Runtime.lean`) has been retired.

Materialization reduces to one certified call of the coupled classifier when there are no SWRL rules. DL-safe SWRL is handled by grounding, lazy CEGAR, and a proved bounded-successor fragment for value-generating rules.

The source tree is layered, with no upward imports (`scripts/check_layers.py`). No correctness proof depends on what the untrusted search computes (`scripts/check_trust.py`). Search parameters live in one `Strategy` record exposed on the command line, and tracing is proof-neutral (`--trace`, `sabrina-dev`).

Gates for every change: `lake build`, `lake build SabrinaTests`, `verify_axioms.py`, `check_layers.py`, `check_trust.py`, W3C conformance 42/42, and `scripts/regression_gate.py` (15 structural canaries). Performance is compared against Konclude.

On the 392-ontology base classification benchmark (60 s timeout, 16 workers), SABRINA verifies **389/392** ontologies (`lean_verified=true`), covering **100% of Konclude-solvable ontologies** and **100% of the base ORE 2015 sample** (including `ore_ont_1123`, which Konclude times out on and SABRINA proves inconsistent in ~11–15 s via the fast ABox refutation probe and Priority 4 `unsupTBox` closure). Extending the benchmark with 300 additional stratified ORE 2015 ontologies (up to 10 MB) brings total coverage to **681/692** Lean-verified (**292/300** on the unseen extension).

## Next steps

1. **Large role-chain / multi-ontology merges (`uberon-ext.owl`, `go-plus.owl`).** Konclude also times out (>60 s) on both. Bit-packed chain-universal BFS (`sharedStep6Run`) and lazy per-node chain-existential propagation (`SatState`, `SharedModel`) removed the earlier CPU bottlenecks; the remaining challenge is scaling shared-model coverage and per-class search across tens of thousands of chain-critical nodes.
2. **Disjunction- and hub-collision-heavy inputs (`pato.owl`).** Konclude also times out (>60 s). `pato.owl` leaves ~9,869 critical classes after saturation; mutually incompatible shared hubs (e.g. acellular `GO_0031012` vs `CL_0000000` cell) collapse `buildSharedLocalModel` coverage to ~8.5%, leaving ~9,000 classes for per-class search and deep vascular classes (`UBERON_0001981`, `CL_2000008`, etc.) exceeding default local-node budgets.
3. **Certified saturation (later).** Make the global saturation emit its derivation for a Kernel checker, so it can change without re-proving soundness and an unproved fast saturation becomes possible.

### Query and session performance for agent workloads

An agent answering competency questions sends many small queries against one ontology. On the
FPSO-BS ontology (FPEO + IOF + BFO + UO + O3PO through a catalog, SROIQ(D), 7,578 TBox axioms, 4
DL-safe SWRL rules), 36 CQs made 486 `owl_query` calls averaging **7.6 s** each, which was 52% of
the total time. Consistency alone takes ~4 s. Every call is a fresh `sabrina-query` process that
re-parses the closure, lowers the rules and runs up to three whole-ontology consistency checks;
nothing is reused. The goal is millisecond answers for the common cases.

Done (2026-12-08/10):

- **Fast entailment with SWRL rules.** `runQuery` decides the entailment reduction with
  `SWRL.decideWithSWRLFast?`, the check consistency requests use, before the classification
  pipeline (`entailsBySWRLFast?`). Asserted-fact queries went from >200 s to 3–6 s; cross-checked
  with Konclude.
- **Fast path in `sabrina-session`** (2026-12-10). The session caches the prepared closure
  (rebuilt at load, assert and retract) and the fast consistency verdict (until the next assert
  or retract), and decides queries on rule ontologies with `entailsBySWRLFast?` before the
  classification pipeline, skipping the consistency check it already knows. On FPSO-BS: load
  0.8 s, first consistency 1.8 s, then 0 s; queries 0.3–1.1 s entailed, 2.5–3.7 s refuted or
  independent (were >25 s).
- **Cached model as an upper bound** (2026-12-10). The fast check's CEGAR loop returns its
  verified model (`SWRL.FastWitness`: the model, the ontology it was checked against, the rules,
  a proof that every ground rule instance holds, and the role closure). The session keeps it
  with the cached consistency, and one-shot queries reuse the one from their first check.
  `FastWitness.satisfies` re-runs `checkModel` on the normalized ontology plus the query or its
  negation (61 ms on FPSO-BS); the model satisfies one of them, so that side needs no search.
  `satisfiesPatched` flips the query's fact in the model (a class atom, or an object edge with
  the edges of its super- or sub-roles), re-runs `checkModel`, and re-checks only the rules that
  mention a changed name; when it passes, `INDEPENDENT` needs no search at all. The SAT side rests
  on the same basis as the fast check's own satisfiable verdict (`checkModel` plus the
  rule-instance check, both proved; see below). On FPSO-BS session queries: `INDEPENDENT` 0.2 s when the flip checks,
  `REFUTED` 0.9 s, `ENTAILED` 0.5–1.2 s; a replay of 90 queries from the CQ run (30 per
  verdict) matched every verdict, ~1 s average.
- **Proved rule-instance check** (2026-12-10). `findViolatedGroundRules_sound`: when the check
  finds no violated ground instance, every DL-safe rule holds in the model's interpretation (for
  any built-in semantics). With `checkModel_models` and `normalizeWithDefs_satisfies_bwd` this
  gives `satisfiableWithRules_of_checkModel` for the CEGAR loop's models, and
  `FastWitness.satisfies_sound` / `FastWitness.satisfiesPatched_sound` for the cached and patched
  models (a rule that mentions no changed name evaluates the same after the patch). The check was
  rewritten as small recursive functions with the same results; the 90-query FPSO-BS replay
  matched every verdict. Still unproved: the step from the CEGAR ontology and rules back to the
  input (the static rule encodings and the `fastConsistencyCheck` fallbacks in
  `decideWithSWRLFastWitness?`).
- **Witness assertion for class-level queries.** The negation of `SubClassOf` /
  `EquivalentClasses` / `DisjointClasses` is `⊤ ⊑ ∃owl:topObjectProperty.(…)`, which the fast check
  handles poorly. A model of `ClassAssertion(ObjectSomeValuesFrom(r e) a)` also models that
  negation (`SWRL.not_entailsWithRules_of_witnessAssertion`), so refuted and independent class
  queries now take ~5 s.

Next, in order:

1. **DRed beyond EL++: RL/SWRL lower bound.** Today DRed (`Services/ABox/IncrementalABox.lean`:
   `checkABoxProof_sound`, `checkABoxProof_mono_add`, `checkABoxProof_retract_preserve`) runs only
   for EL++ TBoxes without rules. SROIQ(D) has no unique materialization, but its deterministic
   part does. Generalise the incremental engine to:
   - OWL 2 RL-style rules: subclass, subproperty, domain and range, inverse, symmetric,
     transitive, property chains, `hasValue`, `someValuesFrom` on the left, `allValuesFrom` on
     the right, disjointness and negative assertions for clashes;
   - plus the DL-safe SWRL rules, which are Datalog over named individuals.

   Every derived fact carries a provenance proof, and retraction uses the same DRed scheme.
   Needed proofs: one soundness theorem per rule against the direct semantics, and a lemma that
   the approximation is entailed by the ontology, so a derived fact is a certified `ENTAILED`
   answer and a derived clash a certified `INCONSISTENT`. This is the lower/upper-bound design of
   PAGOdA (Zhou et al.): Datalog bounds first, full reasoning only for the gap.
2. **Session routing.** For each query:
   - lower bound (DRed materialization) → `ENTAILED`;
   - cached model (done) → not entailed, and the flipped model often settles `REFUTED` versus
     `INDEPENDENT`;
   - only otherwise, full reasoning.

   Most CQ checks (class and property assertions inherited through the hierarchy, inverse and
   symmetric properties, and rules) should then take milliseconds.
3. **Fast entailed class-level queries.** When the witness assertion has no model (the query is
   entailed), the answer still comes from the full pipeline: `ThreePhaseSeparator ⊑
   GasLiquidSeparator` takes over 25 s. Concluding `ENTAILED` from the witness form needs the
   converse lemma: with `r` fresh, redefine `r := {(a, x)}` without changing any axiom or rule.
   That is a role-update invariance lemma (via `restrictToSig`), plus a hypothesis that the
   built-in semantics does not depend on object properties, since `BuiltinSemantics` takes the
   whole interpretation.
4. **Tableau data-range caching.** Profiles of the slow paths are dominated by re-decoding the
   same literals and facets (`intFacetBounds`, `foldIntFacetBounds`, `decodeLiteral`,
   `findDatatype`). Cache compiled facet bounds and decoded literals per branch or problem. This
   also helps the classification timeouts (`ore_ont_16708`; see the investigation on branch
   `wip/classification-timeouts`).

Later tracks:

- **Decomposition:** classify independent parts on separate workers and prove that the merged hierarchy equals the whole ontology's.
- **Checkpointing:** persist the saturation graph and checked evidence, and re-verify on resume.
- **ABox abstraction:** collapse equivalent individuals into summary nodes, refined on clashes.

## Known issues

- 3 remaining 60 s classification timeouts on the 392-ontology base corpus (all 3 also time out in Konclude):
  - `pato.owl` (see step 2).
  - `uberon-ext.owl` and `go-plus.owl` (see step 1).
- Extended 300-ontology ORE 2015 sample (≤10 MB, 292/300 verified; 8 non-verified):
  - 6 timeouts at 60 s (Konclude solves all 6): `ore_ont_7668`, `ore_ont_16708`, `ore_ont_9540`, `ore_ont_9577`, `ore_ont_16853`, `ore_ont_14012`.
  - 2 `UNSUPPORTED`: `ore_ont_3726` (Konclude solves), `ore_ont_10860` (Konclude also fails).
- Agent-style query workloads are slow (see *Query and session performance*): one-off queries
  take 1–8 s on large SROIQ(D) + SWRL ontologies and session queries 0.2–1.2 s; entailed
  class-level queries with rules can exceed 25 s.
- Value-generating SWRL rules outside the admitted bounded-successor fragment (for example, list-index arithmetic) still use the grounding limits.
