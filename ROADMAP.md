# Roadmap

SABRINA is a Lean 4 OWL 2 DL reasoner. Every Lean module builds with zero `sorry` and only `propext`, `Classical.choice` and `Quot.sound` (`scripts/verify_axioms.py`), and every answer is either computed by proved code or certified by a proved checker. [ARCHITECTURE.md](ARCHITECTURE.md) describes the layers and the trust boundary; [CHANGELOG.md](CHANGELOG.md) and the git history record what landed and when.

## Where it stands

Classification runs, in order:

1. **Parallel EL++ completion** for pure EL++ inputs.
2. **Saturation coupled with tableau** (Steigmiller & Glimm, JAIR 54, 2015). One global saturation over an interned core marks what it cannot settle as critical. Non-critical classes are answered from the saturation, proved sound and complete by the unravelling lemma. Critical classes go to a parallel per-class tableau search whose answers are certified by `checkLocalModel` (satisfiable) or `checkIntRefute` (unsatisfiable). Individuals, data properties, role chains and role characteristics are handled in the same graph.
3. **Saturation alone, then consequence-based Horn-SHIQ** with a kernel-checked canonical model.
4. **Exact per-class tableau fallback** (`Strategy/Pipeline/Runtime.lean`): ⊥-locality modules and the proved SROIQ(D) tableau, used only when an input is outside the coupled fragment (e.g. `owl:real`, `HasKey`, or lowered SWRL rules). The legacy v1 pair pipeline (`Engines/CompletionGraph/` and the pair-queue machinery in `Runtime.lean`) has been retired.

Materialization reduces to one certified call of the coupled classifier when there are no SWRL rules. DL-safe SWRL is handled by grounding, lazy CEGAR, and a proved bounded-successor fragment for value-generating rules.

The source tree is layered, with no upward imports (`scripts/check_layers.py`). No correctness proof depends on what the untrusted search computes (`scripts/check_trust.py`). Search parameters live in one `Strategy` record exposed on the command line, and tracing is proof-neutral (`--trace`, `sabrina-dev`).

Gates for every change: `lake build`, `lake build SabrinaTests`, `verify_axioms.py`, `check_layers.py`, `check_trust.py`, W3C conformance 42/42. Performance is compared against Konclude.

## Next steps

1. **Per-class parallel scaling.** At 16 workers the coupled per-class phase costs several times more CPU than at 1 worker, from refcount contention on the shared search context. Fixing it matters most on large inputs (`foodon`), where saturation and parsing are now also on the critical path.
2. **Saturation on large role-chain ontologies.** `uberon-ext` and `go-plus` spend most of their time in role-chain path facts and leave many chain-critical nodes.
3. **Disjunction-heavy inputs.** `pato` has thousands of open disjunctions, and the shared-model build dominates its run (Konclude also times out).
4. **Literals of undeclared datatypes** (`qudt-owl`) in the exact data solver: values with an unconstrained datatype.
5. **Certified saturation (later).** Make the global saturation emit its derivation for a Kernel checker, so it can change without re-proving soundness and an unproved fast saturation becomes possible.

Later tracks:

- **Decomposition:** classify independent parts on separate workers and prove that the merged hierarchy equals the whole ontology's.
- **Checkpointing:** persist the saturation graph and checked evidence, and re-verify on resume.
- **ABox abstraction:** collapse equivalent individuals into summary nodes, refined on clashes.

## Known issues

- `pato.owl` times out (see step 3).
- `qudt-owl.ttl` is rejected as `UNSUPPORTED` (see step 4).
- Remaining ORE 2015 timeouts at 60 s (previously 14; `4961`, `6272`, `11477`, `14334`, `15682`, `1397`, `1478`, `6333`, `15344`, `10109` are now solved in `pipeline.coupled`):
  - Critical-ABox model search does not converge on `ore_ont_3077`.
  - Saturation is slow on `ore_ont_10425`, `15063`, `1123`.
  - `ore_ont_14607` (47 MB, 257k axioms) exhausts memory during normalization/saturation.
- `uberon-ext` and `go-plus` are slow in saturation and memory-heavy (see step 2).
- Value-generating SWRL rules outside the admitted bounded-successor fragment (for example, list-index arithmetic) still use the grounding limits.
