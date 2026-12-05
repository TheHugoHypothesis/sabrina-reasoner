<p align="center">
  <img src="images/logo-dark.webp" alt="SABRINA" width="680">
</p>

# SABRINA

[![CI](https://github.com/TheHugoHypothesis/sabrina-reasoner/actions/workflows/ci.yml/badge.svg)](https://github.com/TheHugoHypothesis/sabrina-reasoner/actions/workflows/ci.yml)

**A kernel-verified SROIQ(D) OWL 2 DL and DL-Safe SWRL reasoner in Lean 4.**

SABRINA proves its decision procedure sound and complete for admitted inputs under its Direct Semantics - zero `sorry`, strictly standard axioms, 183 headline theorems audited, and the W3C OWL 2 DL conformance gate passing 42/42. Search is untrusted; every answer is either computed by proved code or certified by a proved checker.

## What it covers

- **OWL 2 DL & datatypes:** all 16 class constructors, TBox/RBox/ABox reasoning, regular and dependency-acyclic role hierarchies, 33 XML Schema and OWL datatypes (Unicode 17.0.0 XSD 1.1 regular expressions, Exclusive XML Canonicalization), and strict W3C §5.8.1-§5.8.2 / §11.2 validation (`--strict-owl2dl`).
- **DL-Safe SWRL:** Functional-Style Syntax, Turtle, and RDF/XML rules, roll-up and partial/CEGAR grounding, multi-rule concrete fixpoint chaining, and `swrlb:*` built-ins.
- **Reasoning services & formats:** OWL 2 Functional-Style Syntax, RDF/XML 1.1, Turtle 1.1, OASIS XML import catalogs, parallel EL++ classification (`--classify`), ABox realization, inferred-ontology materialization (`--materialize` to `.ofn`, `.ttl`, `.owl`), parallel minimal justifications (`--explain`), hash-indexed ⊥-locality extraction, and incremental sessions (`sabrina-session`).

The formalization also characterizes which role hierarchies the compiler can rank and reduces context-free grammar intersection emptiness to satisfiability under the literal pairwise reading of OWL 2 sections 11.1 and 11.2.

## Build & verification

Use Lean 4.35.0 via the pinned [toolchain](lean-toolchain). The audit and test scripts require Python 3.

```sh
lake build
lake build SabrinaTests LogicTests
python3 scripts/verify_axioms.py
python3 scripts/check_layers.py
python3 scripts/check_trust.py
python3 benchmarks/w3c-owl2-conformance/run_w3c_conformance.py
```

The default build checks [Verification.lean](Verification.lean) and builds `sabrina-query`, `sabrina-session` and `sabrina-dev`. `check_layers.py` enforces the import layering; `check_trust.py` checks that no correctness proof depends on what an untrusted engine computes. CI runs all six gates on every push to `main` and every PR. See [CLI_USAGE.md](CLI_USAGE.md) for the flag reference, [ARCHITECTURE.md](ARCHITECTURE.md) for the layers and trust boundary, and [ROADMAP.md](ROADMAP.md) for milestones and known gaps.

## Quick start

```sh
.lake/build/bin/sabrina-query --classify input.ofn --summary-only --workers 16
.lake/build/bin/sabrina-query --materialize input.ttl -o inferred.owl
.lake/build/bin/sabrina-query --explain input.owl --query "SubClassOf(:A :C)"
```

Use `--workers` for large inputs; the clean subset (BFO, cl-base, doid-base, go-basic, hp-base, ZFA) classifies reliably at 16 workers. `--strategy <preset>` and `--budget` restrict engines and tune search without changing the answer; `--trace` prints stage timings as JSON lines on stderr. `sabrina-dev` drives the same pipeline for diagnostics (`stages`, `critical`, `class`).

## Architecture

**Search where you like, but trust only checkers.** Sources are layered (`Observability`, `Logics`/`Semantics`/`Frontend`, `Calculi`, `Kernel`, `Engines`, `Procedures`, `Strategy`, `Services`, `CLI`) and no module imports a higher layer. Proved calculi and the Kernel's checkers sit below the untrusted engines, so no checker can depend on them.

Classification tries, in order:

- **Parallel EL++.** Pure EL++ ontologies take a parallel, integer-interned completion classifier (SNOMED CT scale, 100k-350k classes).
- **Saturation coupled with tableau.** A global saturation settles most classes; the critical ones go to a parallel per-class tableau search that reuses the saturation (Steigmiller & Glimm, JAIR 2015). Each satisfiable class is certified by a local model (`checkLocalModel`), each unsatisfiable one by a refutation tree (`checkIntRefute`).
- **Saturation and Horn-SHIQ.** The global saturation alone, then consequence-based Horn-SHIQ/SHI saturation with a kernel-checked canonical model.
- **Exact SROIQ(D) tableau.** The complete fallback: verified-model seeding, locality modules, countermodel harvesting, then the proved tableau for the pairs that remain.

Throughout:

- **Certificates, not trust.** Every model and refutation an engine produces is checked by a proved Kernel checker before it closes a pair. Parallelism and budgets change scheduling, never soundness.
- **No early give-up.** When a budget runs out the strategy escalates or switches engine; it never turns a slow case into `UNSUPPORTED`.
- **Locality.** A hash-indexed ⊥-module index confines each search to the module of its signature.
- **Role axioms.** Chains, inverses, symmetry and transitivity are compiled to automata and closed incrementally, with a proof that closure preserves earlier facts.
- **W3C validation.** `--strict-owl2dl` enforces §5.8.1-§5.8.2 declarations and §11.2 global restrictions, so admitted inputs stay inside the supported fragment.
- **Tracing is proof-neutral.** Trace hooks are logically the identity (`rfl`), and the traced coupled classifier is proved equal to the verified one.

## Evaluation

The [counterexamples](counterexamples/) are standalone OWL ontologies. T1 is an inconsistent nine-axiom ontology that OWL API accepts as OWL 2 DL; HermiT 1.4.5.519 and Openllet 2.6.5 report it as consistent.

Run the cross-reasoner boundary audit after building SABRINA. It requires Java 17 or later and Maven.

```sh
python3 benchmarks/sabrina-vs-reasoners/run_boundary_audit.py --out /tmp/boundary_audit.json
```

The [benchmark guide](benchmarks/sabrina-vs-reasoners/README.md) explains how to rerun all six tracks.

## Citation and license

Cite the archived software release [10.5281/zenodo.24521179](https://doi.org/10.5281/zenodo.24521179). See [CITATION.cff](CITATION.cff) for citation metadata and [LICENSE](LICENSE) for the MIT license.
