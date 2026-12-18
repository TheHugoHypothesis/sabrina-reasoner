# Parser conformance

Checks of SABRINA's readers on the official test documents. They compare parsed documents
(RDF graphs and canonical ontologies), not reasoning verdicts, so a parser bug that leaves a
verdict unchanged is still caught. This is phase 2 of the parser assurance plan in ROADMAP.md.

Both scripts call `sabrina-dev` (`lake build sabrina-dev`) and need `rdflib` (`pip install rdflib`).

| Script | Documents | Check |
| --- | --- | --- |
| `rdf_tests.py` | W3C RDF 1.1 Turtle (313 tests) and RDF/XML (166) suites, w3c/rdf-tests at a pinned commit, checked by SHA-256 | Positive syntax tests parse, negative ones are rejected, evaluation tests give the expected N-Triples up to blank-node renaming; and for RDF/XML, the streaming decoder the CLI uses and the reference reader give the same ontology |
| `owl_cross_syntax.py` | Every document of the W3C OWL 2 test cases (`w3c_suite.py`), imports excepted | `xsyntax`: the FSS and RDF/XML versions of a document parse to the same ontology; `stream`: streaming against reference RDF/XML reader; `rdflib`: SABRINA's RDF/XML graph equals rdflib's |

```
python3 benchmarks/parser-conformance/rdf_tests.py           # about 1 s
python3 benchmarks/parser-conformance/owl_cross_syntax.py    # about 10 s
```

`sabrina-dev` has two modes for this, also usable by hand:

- `sabrina-dev parse FILE [--reader fast|reference] [--format auto|ofn|rdfxml|turtle] [--base IRI] [--annotations]`
  prints the canonical ontology: ontology, version and import IRIs, then sorted `decl`,
  `axiom`, `rule` and `annotation` lines, then `unmapped N`. `fast` is the reader the CLI
  uses; `reference` is `FunctionalSyntax.parseDocument`, or `parseTurtle` / `parseRDFXML`
  followed by `mapRDFGraph`.
- `sabrina-dev graph FILE [--format auto|rdfxml|turtle] [--base IRI]` prints the RDF graph as
  N-Triples, blank nodes numbered in order of first use.

Both print `ERROR message` and exit 1 on a rejected document, and run with
`LEAN_ABORT_ON_PANIC=1` under the scripts, so a Lean `panic!` counts as a crash.

## Known failures

`expected_failures.json` lists every known failure with its class and reason; a script fails on
any failure not listed and on any listed entry that now passes, so the list shrinks as bugs are
fixed. Classes, most serious first:

- `wrong-parse`: a valid document read as a different graph or ontology.
- `readers-disagree`: SABRINA's two RDF/XML readers give different results.
- `accepts-invalid`: a document the specification rejects is read anyway.
- `wrong-rejection`: a valid document refused.
- `suite-error`: the test documents themselves differ or are malformed; SABRINA is right.

The current entries are summarized in ROADMAP.md under Parser assurance.
