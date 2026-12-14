# Roadmap

SABRINA is a Lean 4 OWL 2 DL and DL-safe SWRL reasoner. Every module builds with zero `sorry` and only `propext`, `Classical.choice` and `Quot.sound` (`scripts/verify_axioms.py`). [ARCHITECTURE.md](ARCHITECTURE.md) describes the layers and the trust boundary; [CHANGELOG.md](CHANGELOG.md) records what has landed.

## Current state (v1.4.8)

- **Pipeline:** parallel EL++ completion, certified log-checked global saturation coupled with a per-class tableau (`classifyCoupledOrSeed`), Horn-SHIQ, and exact per-class SROIQ(D) tableau on ⊥-modules as complete fallback. Realization and materialization use certified ABox abstraction with summary nodes and clash-guided lazy refinement (`ABoxAbstraction.lean`) on large ABoxes. DL-safe SWRL uses concrete grounding, data-value CEGAR with per-instance symbolic roll-up, and a proved bounded-successor fragment. Sessions combine incremental EL++ and OWL 2 RL + SWRL DRed lower bounds with a cached witness pool and model patching.
- **Official semantics (`realDatatypeMap` / `realBuiltinSem`):** end-to-end theorems cover **every** rule-free OWL 2 DL ontology and query unconditionally (`satisfiable_real_iff_all`, `entails_real_iff_all`, `RealAgree.universal`, `materializeOntologyRuntime_sound_all` — including `owl:real`, custom datatypes, `xsd:pattern`, `rdf:langRange`, `owl:topDataProperty`, `DatatypeDefinition`, `HasKey`, and anonymous individuals), and SWRL consistency, queries, and unrestricted `--classify` (`classifyWithRulesV_unrestricted_correct`) on real-free ontologies with real-safe rules (concrete grounding or data-value CEGAR).
- **Benchmarks (60 s, 16 workers):** 389/392 on the base classification corpus (every Konclude-solvable ontology, plus `ore_ont_1123`), 688/692 with 300 extra ORE 2015 ontologies (0 extended-sample timeouts), and 1427/1428 benchmark files under 5 MB fully certified.
- **Gates:** `lake build`, `lake build SabrinaTests`, `verify_axioms.py`, `check_layers.py`, `check_trust.py`, W3C conformance 44/44, and `regression_gate.py` (15 canaries).

## Open gaps in the guarantee

All rule-free OWL 2 DL gaps are closed. Missing proofs remain only for SWRL rules outside the certified fragment (where the response sets `real_semantics_certified: false` or `lean_verified: false`):

1. **SWRL rules outside the certified fragment:** `owl:real` atoms or datatype definitions with rules, non-`dl-safe` profiles (`swrltab`, `bounded-successor`), unbound data variables, built-ins in heads, temporal built-ins, and unbounded value generation (e.g., non-functional `swrlb:add` chains).

## Next steps

1. **Remaining base-corpus timeouts (`pato`, `uberon-ext`, `go-plus`):** mitigate saturation `PathConsequences` blowup on thousands of role-absorbed chain-affected universals (`univ_aff`) and shared-model hub collisions (Konclude also times out on all three).
2. **Decomposition:** classify independent ontology components on separate workers, with a theorem that the merged hierarchy equals the whole ontology's.
3. **Checkpointing:** persist the saturation graph and checked evidence so large sessions can re-verify and resume without re-saturating.
4. **General value-generating SWRL rules & binary data CSP constraints:** extend `DataCSP` with binary value constraints (`=`, `<`, `≤`, `x = y + c`) and generalize value-generation termination beyond the bounded-successor fragment.

## Known issues

- 3 base-corpus classification timeouts at 60 s (`pato`, `uberon-ext`, `go-plus`; Konclude also times out).
- 1 `UNSUPPORTED` in the extended corpus (`ore_ont_10860`: SWRLTab class variables under `dl-safe`; Konclude also fails).
- Lean 4.36's `grind` emitted an ill-typed proof term in `Termination/Unraveling.lean` (worked around with an explicit case split; not yet reported upstream).
