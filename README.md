<p align="center">
  <img src="images/logo.webp" alt="SABRINA" width="640">
</p>

# SABRINA

[![CI](https://github.com/TheHugoHypothesis/sabrina-reasoner/actions/workflows/ci.yml/badge.svg)](https://github.com/TheHugoHypothesis/sabrina-reasoner/actions/workflows/ci.yml)

**A kernel-verified SROIQ(D) OWL 2 DL and DL-Safe SWRL reasoner in Lean 4.**

SABRINA proves its decision procedure sound and complete for admitted inputs under its Direct Semantics — zero `sorry`, strictly standard axioms, 106 headline theorems audited, and the W3C OWL 2 DL conformance gate passing 42/42.

## What it covers

- **OWL 2 DL & datatypes:** all 16 class constructors, TBox/RBox/ABox reasoning, regular and dependency-acyclic role hierarchies, 33 XML Schema and OWL datatypes (Unicode 17.0.0 XSD 1.1 regular expressions, Exclusive XML Canonicalization), and strict W3C §5.8.1–§5.8.2 / §11.2 validation (`--strict-owl2dl`).
- **DL-Safe SWRL:** Functional-Style Syntax, Turtle, and RDF/XML rules, roll-up and partial/CEGAR grounding, multi-rule concrete fixpoint chaining, and `swrlb:*` built-ins.
- **Reasoning services & formats:** OWL 2 Functional-Style Syntax, RDF/XML 1.1, Turtle 1.1, OASIS XML import catalogs, parallel $\mathcal{EL}^{++}$ classification (`--classify`), ABox realization, inferred-ontology materialization (`--materialize` to `.ofn`, `.ttl`, `.owl`), parallel minimal justifications (`--explain`), hash-indexed ⊥-locality extraction, and incremental sessions (`sabrina-session`).

The formalization also characterizes which role hierarchies the compiler can rank and reduces context-free grammar intersection emptiness to satisfiability under the literal pairwise reading of OWL 2 sections 11.1 and 11.2.

## Build & verification

Use Lean 4.35.0 via the pinned [toolchain](lean-toolchain). The audit and test scripts require Python 3.

```sh
lake build
python3 scripts/verify_axioms.py
python3 benchmarks/w3c-owl2-conformance/run_w3c_conformance.py
```

The default build checks [Verification.lean](Verification.lean) and builds `sabrina-query` and `sabrina-session`. CI runs the same three gates on every push to `main` and every PR. See [CLI_USAGE.md](CLI_USAGE.md) for the full flag reference and [ROADMAP.md](ROADMAP.md) for milestone coverage and known gaps.

## Quick start

```sh
.lake/build/bin/sabrina-query --classify input.ofn --summary-only --workers 16
.lake/build/bin/sabrina-query --materialize input.ttl -o inferred.owl
.lake/build/bin/sabrina-query --explain input.owl --query "SubClassOf(:A :C)"
```

Use `--workers` (not the default) for large inputs; the clean subset (BFO, cl-base, doid-base, go-basic, hp-base, ZFA) classifies reliably at 16 workers. Add `--profile-pairs` to file-mode classification for residual candidate and settlement diagnostics on stderr.

## Architecture

SABRINA is a kernel-verified pipeline with three escalating engines, chosen by the shape of the input:

- **EL++ fast path.** Pure $\mathcal{EL}^{++}$ ontologies take a parallel, integer-interned, kernel-verified classifier (SNOMED CT scale, 100k–350k classes). It works in one model pass, and only falls back to a single-pass classifier when the ontology uses built-in top/bottom object properties.
- **Consequence-based Horn-SHIQ / Horn-SHI path.** General TBoxes are first extracted into an integer-interned Horn $\mathcal{SHIQ}$/$\mathcal{SHI}$ fragment and normalized. The kernel verifies each saturation certificate against the extractor before anything is accepted. A canonical finite model is built, repaired, and kernel-checked; once it passes, its root refutes every class it lacks, and pair-level rechecks reuse the same cached world.
- **Verified-model seeding + exact SROIQ(D) tableau fallback.** For non-EL inputs, the pipeline proposes a finite $\mathcal{SROIQ}(\mathcal{D})$ model (only when the fragment is standard and the role IRI is not composite), kernel-verifies it with `checkModel`, and seeds the search with it before any pair is queried. Residual pairs then run through a parallel, consequence-based sweep (sat sweep) with per-module countermodel harvesting — pairs that a verified model already refutes are closed in O(1). The remaining pairs are refuted by a Horn-encoding model of `a ⊓ ¬b` (batched per left-hand class), and only pairs that still stand reach the exact tableau — staged finite-first, then full.

Conceptually, the pieces that keep the proof kernel-valid at the model level:

- **Verified models are gate-kept.** Every model — whole-problem, per-class, per-pair — is validated by the kernel checker before a pair is closed as entailed. The certificate is only a candidate; soundness is decided, not assumed.
- **O(1)-closed coverage.** Verified models and canonical models refute whole groups of pairs at once (a class model that holds `a` but lacks `b` refutes `a ⊑ b`), so most pairs never touch the tableau.
- **Locality.** A hash-indexed, syntactic bottom-module index means a pair's search is confined to the module where the left-hand and right-hand classes appear — global reasoning is skipped whenever the local module refutes the pair.
- **Role absorption.** Definitions like `X ≡ D ⊓ ∃R.F` are absorbed into the saturated concepts, so the exact tableau only ever sees the unfolded fragment.
- **Forest fold.** The open leaf of the exact search is folded into a finite candidate model; it is accepted only when the checker validates it, so unbounded branches never reach the output stage.
- **Role axioms.** Role chains, inverses, symmetry, transitivity, and qualified-role-chain (Min/Max) constraints are closed incrementally as edges are added, with a proof that closure preserves every earlier fact.
- **Parallelism without trust.** Pair scheduling runs across workers, but each pair still carries its own kernel-checked certificate — parallelism changes scheduling, never soundness.
- **W3C validation.** `--strict-owl2dl` enforces §5.8.1–§5.8.2 declarations and §11.2 global restrictions, so admitted inputs stay inside the supported fragment.

Each engine is supervised by a regression test, and the arithmetic of the whole pipeline — EL++ → FastCB → verified-model seeds → sat sweep → Horn-encoding refutation → exact tableau staged finite-then-full — is the dispatch order in the implementation. See [ROADMAP.md](ROADMAP.md) for the milestone ledger and the diagram notes.

## Evaluation

The [counterexamples](counterexamples/) are standalone OWL ontologies. T1 is an inconsistent nine-axiom ontology that OWL API accepts as OWL 2 DL; HermiT 1.4.5.519 and Openllet 2.6.5 report it as consistent.

Run the cross-reasoner boundary audit after building SABRINA. It requires Java 17 or later and Maven.

```sh
python3 benchmarks/sabrina-vs-reasoners/run_boundary_audit.py --out /tmp/boundary_audit.json
```

The [benchmark guide](benchmarks/sabrina-vs-reasoners/README.md) explains how to rerun all six tracks.

## Citation and license

Cite the archived software release [10.5281/zenodo.24521179](https://doi.org/10.5281/zenodo.24521179). See [CITATION.cff](CITATION.cff) for citation metadata and [LICENSE](LICENSE) for the MIT license.
