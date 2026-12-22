# SABRINA benchmarks

Reproducible benchmark and audit scripts for SABRINA. No third-party ontology corpora or static result snapshots are stored in this repository; external corpora (such as ORE 2015 or OBO Foundry releases) are supplied at runtime via environment variables or flags.

## 1. Cross-reasoner role-hierarchy boundary audit

Reproduces the cross-reasoner audit on the standalone [counterexamples](../../counterexamples/) against OWL API 5.1.20 (`OWL2DLProfile`), JFact 5.0.3, HermiT 1.4.5.519, Openllet 2.6.5, and optionally Konclude. Requires Lean 4.36.0, Python 3, Java 17+, and Maven:

```sh
lake build sabrina-query
python3 benchmarks/sabrina-vs-reasoners/run_boundary_audit.py --out /tmp/boundary_audit.json
KONCLUDE_BIN=/path/to/Konclude python3 benchmarks/sabrina-vs-reasoners/run_boundary_audit.py --out /tmp/boundary_audit.json
```

## 2. ORE 2015 classification vs Konclude

Runs a deterministic sample from an external ORE 2015 directory against SABRINA (`--classify`, 16 workers) and Konclude (`-w 16`):

```sh
ORE_CORPUS_DIR=/path/to/ore2015 KONCLUDE_BIN_DIR=/path/to/konclude/Binaries \
  python3 benchmarks/sabrina-vs-reasoners/run_ore_bench.py /tmp/ore_bench.json 60 60
```

To compare a SABRINA `--saturation-report` TSV against a Konclude OWL/XML taxonomy:

```sh
python3 benchmarks/sabrina-vs-reasoners/compare_saturation_report.py saturation.tsv konclude.owl
```

## 3. Structural regression gate

Runs 17 curated classification canaries with wall-time and peak-RSS budgets against an external corpus directory (`SABRINA_CORPUS_DIR` or `--corpus-dir`):

```sh
python3 scripts/regression_gate.py --corpus-dir /path/to/formal-owl-corpus [--fast]
```

## 4. Self-contained synthetic & conformance suites

- [W3C OWL 2 DL conformance](../w3c-owl2-conformance/run_w3c_conformance.py) — CI gate (44/44).
- [Synthetic locality & classification scaling](../fast-locality/) — `bench_fast_classification.py`, `bench_fast_el_scale.py`, `bench_fast_cb_scale.py`, `bench_snomed_scale.py`.
- [Synthetic datatype scaling](../datatype-scaling/run_datatype_scaling.py).
