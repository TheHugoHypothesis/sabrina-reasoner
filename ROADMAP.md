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
- Value-generating SWRL rules outside the admitted bounded-successor fragment (for example, list-index arithmetic) still use the grounding limits.
