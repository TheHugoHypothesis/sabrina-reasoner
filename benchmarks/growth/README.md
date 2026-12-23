# Growth tests

`run_growth.py` runs SABRINA on generated ontologies at a size `n` and at `n / 4`, and fails when CPU time, memory
or a stage of the pipeline grows faster than expected. It needs no corpus and takes about a minute; CI runs it.

```bash
lake build sabrina-query
python3 benchmarks/growth/run_growth.py                       # all families
python3 benchmarks/growth/run_growth.py --family horn-deep    # one of them
```

From the two runs follows the exponent `k` in `work ~ n^k`. Each family has a limit for it, 1.4 by default. Times
themselves have no limit, so the machine does not matter. Growth that is too steep must also show from `n / 2` to `n`:
an engine that changes its route above some size makes one step there, which is not growth. A family also fails when its answer is not verified, when
the stage it is for did not run, or when the run or a stage takes longer with many workers than with one. A failure
is measured three more times before it counts.

`families.py` has one generator per engine or stage: EL, taxonomy, Horn, saturation, shared models, the coupled
search, the hypertableau, the ABox search, the tableau, the full `--classify` output, and `--materialize` with and
without rules. To add one,
write a function from a size to axioms whose *answer* grows linearly too, and name the trace event that shows that
the intended stage ran (`sabrina-query --trace`).

Families marked `known_steep` grow faster than about linearly today; the reason is given with each. Their limit
only guards against worse. When the cause is fixed, lower the limit and remove the mark.

What these tests do not see: slowdowns by a constant factor, and work that grows only on shapes that no family has.
`scripts/regression_gate.py` and the full benchmark cover real ontologies.
