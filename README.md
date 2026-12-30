<p align="center">
  <img src="images/logo-dark.webp" alt="SABRINA" width="680">
</p>

[![CI](https://github.com/TheHugoHypothesis/sabrina-reasoner/actions/workflows/ci.yml/badge.svg)](https://github.com/TheHugoHypothesis/sabrina-reasoner/actions/workflows/ci.yml)

**A verified reasoner for OWL 2 DL ontologies and DL-safe SWRL rules, written in Lean 4.**

SABRINA searches with fast, untrusted engines and accepts their results only after a checker that is proved correct in Lean. An answer marked `lean_verified: true` is proved for the ontology as it was read, under the official OWL 2 Direct Semantics. The proofs contain no `sorry` and use only Lean's three standard axioms.

## What is proved

- **Answers:** consistency, classification, realization, entailment, materialization and explanations, with and without rules.
- **Completeness:** classification and consistency always reach an answer on rule-free ontologies that pass the strict OWL 2 DL checks, given enough time and memory.
- **Reading `.ofn` files:** the parser follows a written-down W3C grammar. RDF/XML and Turtle are tested, not proved.

[ARCHITECTURE.md](ARCHITECTURE.md) says what still has to be trusted, and [ROADMAP.md](ROADMAP.md) lists the open gaps.

## What it covers

- **OWL 2 DL:** all class constructors, property chains, keys, nominals, and 33 datatypes including `owl:real`. `--strict-owl2dl` refuses ontologies that break the OWL 2 DL rules.
- **SWRL:** DL-safe rules with the `swrlb:` built-ins. `--swrl-profile` selects other readings.
- **Services:** `--classify`, `--materialize`, `--explain`, realization, queries, and incremental sessions (`sabrina-session`).
- **Formats:** functional syntax, RDF/XML, Turtle, and XML import catalogs.

## Results

Solved in 60 s, on the same desktop computer:

| | SABRINA | Konclude 0.7.0 |
|---|---|---|
| 1,936 ontologies: ORE 2015 and modern OBO releases | 1,906 | **1,916** |
| 5,000 ontologies from other sources | **4,882** | 4,782 |
| Total time where both answer | 2,174 s | **1,941 s** |

All but one of the 1,906 answers are `lean_verified`. In the second group, Konclude cannot read 151 of the files that SABRINA solves.

SABRINA passes all 350 runs of the approved W3C OWL 2 DL test suite ([details](benchmarks/w3c-owl2-conformance/README.md)). The [counterexamples](counterexamples/) include small ontologies on which other reasoners give a wrong answer, and the [benchmark guide](benchmarks/sabrina-vs-reasoners/README.md) explains how to repeat the comparisons.

## Quick start

Download SABRINA for [Linux](https://github.com/TheHugoHypothesis/sabrina-reasoner/releases/latest/download/sabrina-linux-x86_64.tar.gz), [Windows](https://github.com/TheHugoHypothesis/sabrina-reasoner/releases/latest/download/sabrina-windows-x86_64.zip), [macOS on Apple Silicon](https://github.com/TheHugoHypothesis/sabrina-reasoner/releases/latest/download/sabrina-macos-arm64.tar.gz) or [macOS on Intel](https://github.com/TheHugoHypothesis/sabrina-reasoner/releases/latest/download/sabrina-macos-x86_64.tar.gz), or use the [Python package](https://github.com/TheHugoHypothesis/sabrina-reasoner-python) (`pip install sabrina-reasoner`).

```sh
sabrina-query --classify input.ofn --summary-only --workers 16
sabrina-query --materialize input.ttl -o inferred.owl
sabrina-query --explain input.owl --query "SubClassOf(:A :C)"
```

Options such as `--workers`, `--strategy` and `--budget` change the speed, never the answer. [CLI_USAGE.md](CLI_USAGE.md) describes every option, the JSON requests and the diagnostics of `sabrina-dev`.

## Integrations

- [sabrina-reasoner-python](https://github.com/TheHugoHypothesis/sabrina-reasoner-python) — Python client and Owlready2 integration (`pip install sabrina-reasoner`).
- [open-ontologies](https://github.com/fabio-rovai/open-ontologies) — Ontology CLI and MCP server with SABRINA as an OWL 2 DL reasoner (`--profile owl-dl-sabrina`).

## Build and verify

Lean 4.36.0 comes with the pinned [toolchain](lean-toolchain). The scripts need Python 3.

```sh
lake build                              # programs and all proofs
lake build SabrinaTests                 # unit tests
python3 scripts/verify_axioms.py        # axioms behind every main theorem
python3 scripts/check_trust.py          # no proof relies on an untrusted engine
python3 scripts/check_layers.py         # import rules
python3 scripts/check_doc_names.py      # names used in these documents exist
python3 benchmarks/w3c-owl2-conformance/run_w3c_conformance.py
```

The programs are in `.lake/build/bin`. CI runs all of this and the parser checks on every push, and the full W3C suite every night.

**Releases.** Run the **Prepare release** workflow with the new version. It sets the version everywhere, tags `main`, and publishes one archive per system, with the page written from [CHANGELOG.md](CHANGELOG.md) (`scripts/release_notes.py`). The programs are built with `lake build -R -K release=true`, which uses the profile [pgo/sabrina.profdata](pgo/sabrina.profdata). Refresh it before a release with `python3 scripts/pgo_profile.py`.

## Citation and license

Cite the archived release [10.5281/zenodo.24521179](https://doi.org/10.5281/zenodo.24521179). [CITATION.cff](CITATION.cff) has the metadata, and the license is [MIT](LICENSE).
