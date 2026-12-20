# Parser conformance

Checks of SABRINA's readers on the official test documents. They compare parsed documents
(RDF graphs and canonical ontologies), not reasoning verdicts, so a parser bug that leaves a
verdict unchanged is still caught. These are phases 2 (official documents) and 3 (generated
documents) of the parser assurance plan in ROADMAP.md.

The scripts call `sabrina-dev` (`lake build sabrina-dev`) and need `rdflib` (`pip install rdflib`).

| Script | Documents | Check |
| --- | --- | --- |
| `rdf_tests.py` | W3C RDF 1.1 Turtle (313 tests) and RDF/XML (166) suites, w3c/rdf-tests at a pinned commit, checked by SHA-256 | Positive syntax tests parse, negative ones are rejected, evaluation tests give the expected N-Triples up to blank-node renaming; and for RDF/XML, the streaming decoder the CLI uses and the reference reader give the same ontology |
| `owl_cross_syntax.py` | Every document of the W3C OWL 2 test cases (`w3c_suite.py`), imports excepted | `xsyntax`: the FSS and RDF/XML versions of a document parse to the same ontology; `stream`: streaming against reference RDF/XML reader; `rdflib`: SABRINA's RDF/XML graph equals rdflib's |

```
python3 benchmarks/parser-conformance/rdf_tests.py           # about 1 s
python3 benchmarks/parser-conformance/owl_cross_syntax.py    # about 10 s
```

`sabrina-dev` has two modes for this, also usable by hand:

- `sabrina-dev parse FILE [--reader fast|reference] [--format auto|ofn|rdfxml|turtle] [--base IRI] [--annotations] [--count-only]`
  prints the canonical ontology: ontology, version and import IRIs, then sorted `decl`,
  `axiom`, `rule` and `annotation` lines, then `unmapped N` (or just counts with `--count-only`,
  used by `fuzz.py` so rendering cannot amplify memory). `fast` is the reader the CLI
  uses; `reference` is `FunctionalSyntax.parseDocument`, or `parseTurtle` / `parseRDFXML`
  followed by `mapRDFGraph`.
- `sabrina-dev graph FILE [--format auto|rdfxml|turtle] [--base IRI]` prints the RDF graph as
  N-Triples, blank nodes numbered in order of first use.

Both print `ERROR message` and exit 1 on a rejected document, and run with
`LEAN_ABORT_ON_PANIC=1` under the scripts, so a Lean `panic!` counts as a crash.

## Round trips and metamorphic tests

`roundtrip.py` generates random ontologies and checks properties of SABRINA's readers and
writers on each. The generator (`ofn_gen.py`) shares no code with SABRINA: it builds an
ontology as a syntax tree, writes it as Functional-Style Syntax and computes the canonical lines
`sabrina-dev parse` must print. It covers every axiom, class-expression and data-range
constructor, nested expressions, anonymous individuals, built-in datatypes with edge-case
lexical forms, punning, annotations and DL-safe SWRL rules.

```
python3 benchmarks/parser-conformance/roundtrip.py              # 200 documents, seed 1, about 2 min
python3 benchmarks/parser-conformance/roundtrip.py --count 1000 --seed 7 --out /some/dir
```

| Property | Check |
| --- | --- |
| `parse-fast`, `parse-reference` | the generated OFN parses, with both readers, to exactly the expected canonical lines |
| `ofn-noise`, `ofn-noise-reference` | a variant with other prefixes, whitespace, comments, axiom order, axiom annotations and anonymous-individual labels parses to the same axioms |
| `ofn-shuffle` | a variant with the operands of n-ary constructors reordered parses to the same normal form |
| `rt-ofn` | SABRINA's OFN writer (`sabrina-dev render --to ofn`, the `--materialize` writer) gives a document that parses back to the same ontology |
| `rt-nt`, `rt-ttl`, `rt-rdfxml-fast`, `rt-rdfxml-reference` | the RDF encoding (N-Triples, and the Turtle and RDF/XML writers) reads back through the RDF-to-OWL mapping as the same ontology, up to the RDF mapping's normal forms (n-ary axioms as pairs, `owl:Thing` units) |
| `writer-ttl`, `writer-rdfxml` | rdflib reads SABRINA's Turtle and RDF/XML as the same graph as its N-Triples |
| `reader-turtle`, `reader-turtle-base`, `reader-xml`, `reader-xml-base`, `reader-pretty-xml`, `reader-xml-reference` | rdflib's own serializations of that graph (abbreviated Turtle, `@base` and `xml:base` with relative IRIs, typed node elements, collections) read as the same ontology as SABRINA's |
| `reader-xml-abbrev`, `reader-xml-abbrev-reference` | the same graph written by `rdfxml_abbrev.py` with the RDF/XML abbreviations at random (typed nodes, property attributes, `parseType="Resource"` and `"Collection"`, nested and `rdf:nodeID` blank nodes, `xml:base`) reads the same with both RDF/XML readers |

A serialization rdflib cannot write faithfully (it reparses to a different graph, or rdflib
raises) is counted as unchecked rather than failed: rdflib's Turtle writer rewrites some lexical
forms (`"+7"^^xsd:integer` as `7`) and its pretty-xml writer drops triples on list nodes.

`canon.py` compares canonical lines: exactly for OFN, and for RDF round trips up to the normal
forms of the mapping, with anonymous individuals renamed by their neighbourhood, so that labels
chosen by a reader do not matter.

Each failure is shrunk (delta debugging over axioms, then simpler expressions) and the minimal
document written to `--out`. Generator features that trigger a known bug are listed under
`roundtrip-features` in `expected_failures.json`; the default run leaves them out, then
generates `--probe-count` documents for each with the feature forced, and fails if a probe no
longer fails, so the entry is removed once the bug is fixed. `--features` chooses features by
hand (`all`, a comma list, or `""` for none).

`sabrina-dev render FILE --to ofn|ttl|rdfxml|nt` reads a document with the CLI's reader and
writes it with the `--materialize` writers (`nt`: the RDF encoding as N-Triples).

## Fuzzing for crashes, hangs and blow-ups

`fuzz.py` has two parts. Both parse with both readers (`sabrina-dev parse --reader fast|reference`),
each run in its own process with `LEAN_ABORT_ON_PANIC=1`, a time limit, a resident-memory
limit, no core dumps and an 8 GiB address-space backstop.

```
python3 benchmarks/parser-conformance/fuzz.py                       # 1000 mutants, then scaling; about 2 min
python3 benchmarks/parser-conformance/fuzz.py --only mutation --iterations 5000 --seed 7
python3 benchmarks/parser-conformance/fuzz.py --only scaling --family nest-list
```

- **Mutation.** Seeds: the W3C RDF Turtle and RDF/XML suites, the W3C OWL 2 test cases, the
  round-trip generator's documents (as OFN, and as Turtle and RDF/XML by `sabrina-dev render`)
  and, when present, the small files of the local ORE corpus. Mutations work on bytes
  (deletion, duplication, swaps, invalid UTF-8, bit flips, truncation), on tokens (deletion,
  duplication, swaps, keywords of the syntax) and on structure (nesting 10³–10⁶ levels deep,
  balanced or not; IRIs, literals, names, comments and numbers of 10⁴–3·10⁶ characters; BOMs,
  CRLF, CR; in RDF/XML entities, nested entity expansion, CDATA, processing instructions,
  duplicate attributes and namespace redefinitions). Rejecting a mutant is fine; a signal, an
  exit code other than 0 or 1, a panic, a timeout or the memory limit is a finding. Findings are
  confirmed by a second run; crashes and panics are shrunk by delta debugging.
- **Scaling.** 47 families of valid documents (many statements, deep nesting, wide lists, long
  literals and IRIs, many prefixes, one subject with many properties, XML literals, entities,
  ...) are parsed at doubling sizes until a parse takes about a second. A family whose time
  grows more than `--ratio` (3) times per doubling grows faster than its input (quadratic is
  4), and is a finding; so is a crash at some size.

Findings go to `--out`, each with its input, the command and the error. Known ones are listed
under `fuzz` in `expected_failures.json` by signature; the run fails on a new one, and on a
listed scaling finding that no longer occurs.

## Regression fixtures

`fixtures.py` reads every document in packages/sabrina/tests/data/parser with both readers and
compares the canonical parse, and for Turtle and RDF/XML the RDF graph (`sabrina-dev graph`),
with `NAME.<ext>.expected`; an expected file starting with `ERROR` requires a rejection. Each
fixture records a bug that was fixed; a minimized failure from `roundtrip.py` or `fuzz.py`
joins them once fixed (`--update` writes the expected files; check them by hand). It also
builds every scaling family of `fuzz.py` at about 4 MB and requires both readers to parse it
within 30 s.

## In CI

`ci.yml` runs, after the build, `fixtures.py`, `rdf_tests.py`, `owl_cross_syntax.py`,
`roundtrip.py --count 200 --seed 1` and `fuzz.py --only mutation --iterations 2000 --seed 1`
(about 3 minutes on a GitHub runner). `nightly.yml` runs 500 round-trip documents, 8 000
mutants and the scaling check with the run's id as seed, and uploads what they find.
Dependencies: `pip install -r benchmarks/parser-conformance/requirements.txt`.

## Known failures

`expected_failures.json` lists every known failure with its class and reason; a script fails on
any failure not listed and on any listed entry that now passes, so the list shrinks as bugs are
fixed. Classes, most serious first:

- `wrong-parse`: a valid document read as a different graph or ontology.
- `readers-disagree`: SABRINA's two RDF/XML readers give different results.
- `accepts-invalid`: a document the specification rejects is read anyway.
- `wrong-rejection`: a valid document refused.
- `wrong-output`: a document SABRINA writes does not denote the ontology it was given.
- `suite-error`: the test documents themselves differ or are malformed; SABRINA is right.

Current results:

| Check | Agree | Known failures |
| --- | --- | --- |
| RDF 1.1 Turtle suite | 313 / 313 | — |
| RDF 1.1 RDF/XML suite | 166 / 166 | — |
| RDF/XML suite, streaming vs reference reader | 166 / 166 | — |
| OWL 2 test cases, FSS vs RDF/XML | 69 / 77 | 8, all errors in the test documents (checked one by one) |
| OWL 2 test cases, streaming vs reference reader | 671 / 673 | 2: the readers disagree on the ontology IRI when the only `owl:Ontology` node is the object of `owl:backwardCompatibleWith`; one premise imports its own location, which the test does not supply |
| OWL 2 test cases, SABRINA vs rdflib graph | 632 / 632 | — (41 not compared: rdflib itself returns a relative IRI) |

The bugs these checks found, and their fixes, are in CHANGELOG.md.
