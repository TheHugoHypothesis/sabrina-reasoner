# W3C OWL 2 conformance

Two runners:

- `run_w3c_conformance.py`: the 44-case gate (CI). Hand-picked cases covering parsing,
  imports, entailment, classification, realization and SWRL.
- `run_w3c_suite.py`: the full approved W3C OWL 2 test suite for OWL 2 DL reasoners
  under the Direct Semantics, scored as in OWL 2 Conformance §2.2.

## Full suite

```
python3 benchmarks/w3c-owl2-conformance/run_w3c_suite.py --jobs 16
```

The suite export (`https://www.w3.org/2009/11/owl-test/all.rdf`) is downloaded once,
checked against a pinned SHA-256 and cached in `$SABRINA_W3C_CACHE`
(default `~/.cache/sabrina/w3c-owl2`); `--suite <file>` uses a local copy.

Selection: test cases with status Approved, species DL, semantics Direct (and not denied
by a negative assertion). Each test type of a case is one run:

| kind                  | runs |
|-----------------------|-----:|
| consistency           |  169 |
| inconsistency         |   97 |
| positive entailment   |   75 |
| negative entailment   |    9 |
| **total**             |  350 |

Every run is executed once per premise syntax the case provides (functional syntax and/or
RDF/XML), each in its own `sabrina-query` process pinned to one core with a 60 s timeout
(`--timeout`). Entailment runs pass the conclusion ontology; anonymous individuals in it are
existentially quantified over the whole conclusion (`Semantics/OWL2/ConclusionEntailment.lean`),
and a tree of them is proved equivalent to one class assertion (`rollUpGroup?_models`).

Outcomes: pass, wrong (a definite answer that contradicts the expected one), declined
(UNSUPPORTED / UNKNOWN / parse error), timeout, crash. A positive entailment is also passed by
an inconsistent premise. The report gives per-syntax counts and per-run counts in two modes:
a run passes "in some syntax" if any of its premise syntaxes passes, and "in every syntax" if
all do. The script exits 1 if any answer is wrong. `--only <substring>` selects cases,
`--out <file>` writes all results as JSON, `--strict` adds `--strict-owl2dl`.

### Known non-passes

- `New-Feature-Rational-002`, `-003` (RDF/XML only): the published RDF/XML ends the
  `owl:oneOf` list with `rdf:rest rdf:resource="…22-rdf-syntax-ns#"` instead of `rdf:nil`, a
  malformed list that is rejected. The functional-syntax premises of both cases pass.

All 350 approved runs pass in at least one syntax (350/350, 0 wrong, 0 timeouts; 348/350 in
every syntax).
