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

## Known gaps (honest)

- Two regression-example modules (`Transitions.lean`, `TextbookSRIQABoxAdmissionExamples.lean`) are commented out until the L–O changes stabilize; their content is preserved in place and tracked in [ROADMAP.md](ROADMAP.md).
- `uberon-base.owl` (1.1 MB) is not classified end-to-end — acceptance gate (90 s / 16 workers) is unverified after P1/P2/P3.
- Large-size cases (`chebi-lite`, `go-plus`, `mondo-base`, `pato`, `foodon`, `envo-base`) are not classified; see [ROADMAP.md](ROADMAP.md) for the full list.

## Evaluation

The [counterexamples](counterexamples/) are standalone OWL ontologies. T1 is an inconsistent nine-axiom ontology that OWL API accepts as OWL 2 DL; HermiT 1.4.5.519 and Openllet 2.6.5 report it as consistent.

Run the cross-reasoner boundary audit after building SABRINA. It requires Java 17 or later and Maven.

```sh
python3 benchmarks/sabrina-vs-reasoners/run_boundary_audit.py --out /tmp/boundary_audit.json
```

The [benchmark guide](benchmarks/sabrina-vs-reasoners/README.md) explains how to rerun all six tracks.

## Citation and license

Cite the archived software release [10.5281/zenodo.24521179](https://doi.org/10.5281/zenodo.24521179). See [CITATION.cff](CITATION.cff) for citation metadata and [LICENSE](LICENSE) for the MIT license.
