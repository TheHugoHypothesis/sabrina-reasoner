# Roadmap

SABRINA is a Lean 4 OWL 2 DL and DL-safe SWRL reasoner. Every module builds with zero `sorry` and only `propext`, `Classical.choice` and `Quot.sound` (`scripts/verify_axioms.py`). [ARCHITECTURE.md](ARCHITECTURE.md) describes the layers and the trust boundary; [CHANGELOG.md](CHANGELOG.md) records what has landed.

## Current state (v1.4.9)

- **Pipeline:** parallel EL++ completion (including compact simple-ABox separation), certified EL-Core ⊥-locality modular classification with positive-monotone object-property erasure (`ELCoreModular.lean`), certified log-checked global saturation coupled with a per-class tableau (`classifyCoupledOrSeed`), Horn-SHIQ, and exact per-class SROIQ(D) tableau on ⊥-modules as complete fallback. Classification, realization, and materialization use certified ABox abstraction with summary nodes and clash-guided lazy refinement (`ABoxAbstraction.lean`) on large ABoxes. DL-safe SWRL uses concrete grounding, data-value CEGAR with per-instance symbolic roll-up, and a proved bounded-successor fragment. Sessions combine incremental EL++ and OWL 2 RL + SWRL DRed lower bounds with a cached witness pool and model patching.
- **Official semantics (`realDatatypeMap` / `realBuiltinSem`):** end-to-end theorems cover **every** rule-free OWL 2 DL ontology and query unconditionally (`satisfiable_real_iff_all`, `entails_real_iff_all`, `RealAgree.universal`, `materializeOntologyRuntime_sound_all` — including `owl:real`, custom datatypes, `xsd:pattern`, `rdf:langRange`, `owl:topDataProperty`, `DatatypeDefinition`, `HasKey`, and anonymous individuals), and SWRL consistency, queries, and unrestricted `--classify` (`classifyWithRulesV_unrestricted_correct`) on real-free ontologies with real-safe rules (concrete grounding or data-value CEGAR).
- **Benchmarks (60 s, 16 workers):** **1,854 / 1,920 (96.56%)** on the full ORE 2015 classification corpus (**1,852** Lean-verified), and **1,868 / 1,937** including 17 modern OBO releases (Konclude 0.7.0: 1,904 / 1,920 ORE; head-to-head: both 1,862, only SABRINA 6, only Konclude 55, neither 14).
- **Gates:** `lake build`, `lake build SabrinaTests`, `verify_axioms.py`, `check_layers.py`, `check_trust.py`, W3C conformance 44/44, and `regression_gate.py` (15 canaries).

## Open gaps in the guarantee

All rule-free OWL 2 DL gaps are closed. Missing proofs remain only for SWRL rules outside the certified fragment (where the response sets `real_semantics_certified: false` or `lean_verified: false`):

1. **SWRL rules outside the certified fragment:** `owl:real` atoms or datatype definitions with rules, non-`dl-safe` profiles (`swrltab`, `bounded-successor`), unbound data variables, built-ins in heads, temporal built-ins, and unbounded value generation (e.g., non-functional `swrlb:add` chains).

## Next steps

1. **Close the remaining 55 Konclude-only ORE 2015 ontologies:**
   - **Small `< 5 MB` stalls & blowups (15 ontologies):** debug single-class refutation budget failures in `UnsatProof.lean` (`ore_ont_4903`, `ore_ont_934`, `ore_ont_6134`) and GCI/cardinality blowups (`ore_ont_6298`, `ore_ont_12432`, `ore_ont_12451`, `ore_ont_3080`).
   - **3 small `UNSUPPORTED` ontologies** (`ore_ont_9600`, `ore_ont_13129`, `ore_ont_12955`): diagnose exact fragment rejections.
   - **Large Horn-SHIQ / FMA / giant ontologies (~37 ontologies):** reduce saturation memory & critical-node counts on 40–584 MB ontologies and extend `ELCoreModular` to union-defined / inverse-property families (`ore_ont_14817`, `ore_ont_9835`).
2. **Modern OBO timeouts (`pato`, `uberon-ext`, `go-plus`):** mitigate saturation `PathConsequences` blowup on thousands of role-absorbed chain-affected universals (`univ_aff`) and shared-model hub collisions (Konclude also times out on all three).
3. **Checkpointing:** persist the saturation graph and checked evidence so large sessions can re-verify and resume without re-saturating.
4. **General value-generating SWRL rules & binary data CSP constraints:** extend `DataCSP` with binary value constraints (`=`, `<`, `≤`, `x = y + c`) and generalize value-generation termination beyond the bounded-successor fragment.

## Known issues

- 3 modern OBO classification timeouts at 60 s (`pato`, `uberon-ext`, `go-plus`; Konclude also times out).
- 4 `UNSUPPORTED` in the full ORE 2015 corpus (`ore_ont_10860`: SWRLTab class variables under `dl-safe`, Konclude also fails; `ore_ont_9600`, `ore_ont_13129`, `ore_ont_12955`: outside exact classification fragment).
- Lean 4.36's `grind` emitted an ill-typed proof term in `Termination/Unraveling.lean` (worked around with an explicit case split; not yet reported upstream).
