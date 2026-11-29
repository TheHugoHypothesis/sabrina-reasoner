# Expressive classification benchmark

Use the same workload for milestones L–O. Compare one technique at a time with the previous verified build, then run the combined build. Save the exact input and binary hashes, import closure, machine details, worker count, resource limits, and raw outputs. Use at least three sequential runs for performance claims and report the median, range, and every timeout. Run the timing comparison without tracing and collect internal counters in separate runs.

## Workload

- **Acceptance:** fixed `uberon-base.owl` snapshot, 16 workers (8 cores, 16 hardware threads), 90 s end to end. Preserve the exact input and import closure from the initial J measurement.
- **Release controls:** FPSO-BS (`fpeo.ttl` with its catalog), Cell Ontology base, HPO base, and the synthetic 50,000-class Horn input. Retain the historical 180 s diagnostic cap for HPO as a separate result when comparing with earlier measurements.
- **Regression comparisons:** ORE 14746, 15331, 7639, 13306, 13503, and 1526. Include ORE 5107 in the stress group and record its timeout separately.
- **Held-out comparisons:** the [pinned holdout manifest](expressive-held-out.json) selects four additional ORE files from the consolidated corpus by syntax before timing them. It covers a Horn candidate, an expressive TBox, a mixed TBox/ABox, and role chains with universal restrictions. Keep the two stalled Uberon pairs in the diagnostic group.
- **Controlled scaling:** use generated variations of existing workloads to vary one property at a time: role hierarchy depth, repeated universal restrictions, disjunctive axioms, repeated left-hand contexts, and ABox size. Include the small conformance fixtures as correctness controls.

| Milestone or technique | Additional measurements |
| --- | --- |
| L · Role language and hierarchy reuse | CPU at equal visited states, role compilations and hierarchy closure computations, full exact query wall time, peak RSS |
| M · Saturation, fragment routing, and checked repair | Candidates settled by each path, checked consequences and repairs, rejected certificates, bounded visits and exact calls avoided |
| N · Countermodel, refutation, and expansion reuse | Hits and misses, additional pairs resolved per checked result, check and replay CPU, evictions, retained bytes |
| O · Absorption and deterministic propagation | Forced steps, remaining binary splits, visits, and verdict time |
| O · Blocking and dependency-directed pruning | Nodes created and blocked, clash dependencies and skipped branches, exact visits and verdict time |
| O · Parallel scheduling | One-worker and 16-worker time, worker utilization, cancelled or duplicated work, deterministic output agreement |

For every row, keep baseline and candidate classification hashes, `lean_verified`, wall time, CPU, peak RSS, and status. A timeout is an outcome even if internal counters improved. Compare Konclude and HermiT on the same consolidated inputs with equal limits, and ELK only on its supported profile. Compare a common canonical hierarchy over the same named classes after accounting for equivalences, top, bottom, and unsatisfiable classes. The external tools provide comparison results. Sabrina's classification still requires Lean verification.

## Run the Sabrina comparison

Use Python 3.11 or later on Linux. Prepare a JSON array of cases with `id`, `input`, and optional `catalog`, `timeout_s`, and expected `input_sha256` or `catalog_sha256` digests. Paths are relative to the manifest. Record or consolidate the import closure before cross-reasoner comparisons.

```json
[
  {"id": "uberon", "input": "uberon-base.owl", "timeout_s": 90},
  {"id": "hp", "input": "hp-base.owl", "timeout_s": 180}
]
```

```sh
python3 benchmarks/sabrina-vs-reasoners/run_expressive.py \
  --manifest /tmp/expressive-inputs/suite.json --baseline /tmp/sabrina-query-baseline \
  --candidate .lake/build/bin/sabrina-query --out-dir /tmp/expressive-results
```

The runner alternates the order of the two builds across repetitions, saves both raw streams, checks classification hash agreement for successful runs, and writes medians and ranges to `summary.json`. Use `--profile-pairs` in a separate invocation for the available locality, bounded, and exact counters. The technique-specific counters in the table are measurement requirements for the respective milestones. Use the existing external reasoner harnesses or CLIs for those comparisons.

The runner records timeouts in the results and continues through the suite. For acceptance, check that the candidate row for Uberon completed with `lean_verified: true` within its 90 s limit.
