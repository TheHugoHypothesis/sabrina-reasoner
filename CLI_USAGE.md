# SABRINA CLI Usage Guide

Practical reference for running **SABRINA** from the command line on OWL 2 DL ontologies (`.ofn`, `.ttl`, `.owl` / RDF-XML) and DL-Safe SWRL rules.

---

## 1. Binaries & Quick Setup

Both binaries are native Linux executables that run **directly on your host** (no container needed to execute them):

- **One-shot CLI:** `sabrina-reasoner/.lake/build/bin/sabrina-query`
- **Incremental session server:** `sabrina-reasoner/.lake/build/bin/sabrina-session`

For convenience in your terminal session, set short variables or aliases:

```bash
SABRINA="/home/elliot/Desktop/God Ex Machina/00 Workbook/BFO Lean/sabrina-reasoner/.lake/build/bin/sabrina-query"
SABRINA_SESSION="/home/elliot/Desktop/God Ex Machina/00 Workbook/BFO Lean/sabrina-reasoner/.lake/build/bin/sabrina-session"
```

---

## 2. Supported Formats & Import Resolution

- **Input syntax (auto-detected):**
  - OWL 2 Functional-Style Syntax (`.ofn`)
  - Turtle 1.1 (`.ttl`)
  - RDF/XML 1.1 (`.owl`, `.rdf`, `.xml`)
  - DL-Safe SWRL rules embedded in any of the three formats
  - SQWRL queries (rules using any `http://sqwrl.stanford.edu/` built-in, such as `sqwrl:select`) are queries, not axioms: they are left out of reasoning and counted in the `ignored_sqwrl_queries` response field
- **Multi-file `owl:imports`:**
  - `--catalog <path/to/catalog-v001.xml>` — loads a Protégé / OASIS XML import catalog (can be passed multiple times).
  - `--import-dir <dir>` — scans a directory of ontology files to resolve `owl:imports` (can be passed multiple times).
- **Strict W3C OWL 2 DL mode:**
  - Add `--dl-profile owl2-dl-strict` (alias `--strict-owl2dl`) to any command to enforce W3C §5.8.1–§5.8.2 declarations/punning and §11.2 global restrictions.
- **Profiles (which semantics an answer is about):** see §3.1. Both are echoed in every response `scope` as `"dl_profile"` and `"swrl_profile"`.

---

## 3. Complete `sabrina-query` Flag Reference

| Flag | Description |
|---|---|
| `--classify <file>` | Classify the ontology (consistency, unsatisfiable classes, full subsumption hierarchy, equivalences, direct parents). |
| `--saturation-report <file>` | Run the experimental V2 TBox saturation and print diagnostic counts and timings as JSON. With `-o`, also write a TSV of source classes, statuses, and proposed subsumers. |
| `--summary-only` | With `--classify`: print only counts & verdict instead of the full class/subsumption arrays. |
| `--workers <n>` | Parallel worker threads (default: `8`; e.g., `--workers 16` on an 8-core / 16-thread CPU). |
| `--profile-pairs` | With `--classify`: emit per-pair residual candidate & settlement diagnostics on `stderr`. |
| `--materialize <file>` | Compute and export an ontology containing inferred axioms. |
| `-o <file>` / `--output <file>` | With `--materialize`: write rendered ontology to `<file>` and print JSON metadata to `stdout`. Omit to print the rendered ontology directly to `stdout`. |
| `--format <ofn\|ttl\|rdfxml>` | With `--materialize`: force output serialization format (otherwise inferred from `-o` extension or input file). |
| `--inferred-only` | With `--materialize`: omit asserted axioms and output only inferred axioms. |
| `--all-inferred` | With `--materialize`: include full transitive `SubClassOf` and `ClassAssertion` closure instead of direct parents/types only. |
| `--types-only` | With `--materialize`: omit object and data property assertions (class assertions, sameAs and sub-properties only; comparable to realization in other reasoners). |
| `--strategy <preset>` | With `--classify` / `--materialize`: which engines may run. `default` (all), `horn-only`, `saturation-only`, `coupled-only`, `tableau-only`. The exact tableau always stays as the complete final fallback, so every preset gives the same answer; only speed differs. A non-default strategy is echoed as `"strategy"` in the JSON response. |
| `--trace` | Print structured stage events as JSON lines on `stderr` (`{"trace":"coupled.saturate","ms":391,...}`): read, parse, each engine attempt, every stage of the coupled classifier, materialization, rendering. Does not change the answer or `stdout`. For deeper diagnostics see `sabrina-dev` (`stages`, `materialize`, `saturation`, `critical`, `class`). |
| `--budget <key=value,...>` | Search parameters, applied on top of the preset: `sat`, `sat-levels`, `nodes`, `unsat`, `crit-abox`, `abox-refute`, `abox-refute-tries`, `warm-cache`, `tasks-per-worker`, `horn-critical-ratio`, `model-seed-max-axioms`, and `shared-seeds` / `crit-abox-seeds` (colon-separated, e.g. `shared-seeds=0:1:2`). Answers stay certified; a small budget only makes a query fall through to the next engine. |
| `--explain <file>` | Compute minimal justifications (explanations) for inconsistency, or for a specific `--query` entailment. |
| `--query <ofn-axiom>` | With `--explain`: target axiom in OWL 2 Functional-Style Syntax (e.g. `"SubClassOf(:Dog :Animal)"`). |
| `--max-justifications <n>` | With `--explain`: maximum number of minimal justifications to enumerate (default: `5`). |
| `--catalog <file>` | Load an OASIS `catalog-v001.xml` for `owl:imports` resolution. |
| `--import-dir <dir>` | Load all ontologies in `<dir>` for `owl:imports` resolution. |
| `--dl-profile <owl2-dl\|owl2-dl-strict>` | How the OWL part is read (§3.1). Default `owl2-dl`. |
| `--strict-owl2dl` | Alias for `--dl-profile owl2-dl-strict`: enforce strict W3C OWL 2 DL syntax, declarations, and global restrictions. |
| `--swrl-profile <dl-safe\|bounded-successor\|swrltab>` | How SWRL rules are read (§3.1). Default `dl-safe`. |
| *(no file flag; reads `stdin`)* | Accept a JSON array request (`sabrina-ofn-query-v1`, `sabrina-classify-v1`, `sabrina-realize-v1`, `sabrina-materialize-v1`, `sabrina-explain-v1`). Classify and materialize requests accept a `"strategy"` object in their options object, e.g. `{"strategy": {"preset": "horn-only", "coupled": {"sat": 6000}, "engines": {"saturation": true}}}`; field names are those of the echoed `"strategy"` response object. |

### 3.1 DL and SWRL profiles

A profile chooses the semantics; `--strategy` and `--budget` only choose engines and never change an answer. Two profiles can give different answers for the same document, so both are reported in `scope`. In JSON requests put `"dl_profile"` and `"swrl_profile"` in the options object; CLI flags are the defaults for piped requests.

| Profile | Meaning |
|---|---|
| `--dl-profile owl2-dl` *(default)* | OWL 2 Direct Semantics with lenient structural checks. |
| `--dl-profile owl2-dl-strict` | Also enforce W3C §5.8.1–§5.8.2 typing/punning and the §11.2 global restrictions. |
| `--swrl-profile dl-safe` *(default)* | Motik–Sattler–Studer DL-safe semantics (rule variables bind to named individuals) with the W3C `swrlb:` built-ins. Recursive successor rules (`swrlb:add(?y, ?x, 1)`) are decided by the bounded-successor reduction when it applies; other rules by eager or lazy (CEGAR) grounding. |
| `--swrl-profile bounded-successor` | The same DL-safe semantics, decided only by the verified bounded-successor reduction. Inputs outside its fragment are `UNSUPPORTED` with the admission reason, instead of using other groundings. `--classify` only. |
| `--swrl-profile swrltab` | DL-safe semantics extended with the SWRLTab meta built-ins `abox:hasClass(?e, ?H)`, `tbox:isSubClassOf(?H1, ?H2)` and `tbox:isOWLClass(?H)`. Class variables range over the named classes; `hasClass` is a class atom, `isSubClassOf` means the OWL ontology *without the rules* entails the subsumption (stratified, reflexive), `isOWLClass` means a named class. Each such rule is expanded into DL-safe rules (`SWRLTab.expandRule_iff` proves the expansion equivalent); responses report `swrltab_meta_rules` and `swrltab_expanded_rules`. Not a W3C semantics. |

Under `dl-safe` and `bounded-successor`, a SWRLTab built-in is rejected by name before any grounding, with a hint to select `swrltab`. Other SWRLTab libraries have no semantics in any profile. SQWRL queries are ignored in every profile (`ignored_sqwrl_queries`).

---

## 4. Common Usage Patterns

### Inspect V2 saturation

```bash
"$SABRINA" --saturation-report input.ofn -o saturation.tsv
konclude classification -w 16 -i input.ofn -o konclude.owl
python3 benchmarks/sabrina-vs-reasoners/compare_saturation_report.py saturation.tsv konclude.owl
```

Use the same self-contained ontology for both commands. The report uses the original class signature, including declarations. Its `complete` status means the graph raised neither a criticality nor a clash flag under its current rules. The comparison checks complete rows for exact subsumers, critical rows for extra subsumers, and clashed rows for unsatisfiability. The JSON counts distinct scoped witnesses created for forward universal restrictions, lists problem features outside the graph's rule set, and sets `lean_verified` to `false`. Use `--classify` for verified answers.

### Pattern 1: Classify an Ontology (`--classify`)

#### Quick summary check
```bash
"$SABRINA" --workers 16 --classify my_ontology.owl --summary-only | jq .
```

#### Multi-file ontology with a Protégé `catalog-v001.xml`
```bash
"$SABRINA" \
  --catalog /path/to/catalog-v001.xml \
  --workers 16 \
  --classify /path/to/main.ttl \
  --summary-only | jq .
```

#### Full classification + inspecting results with `jq`
```bash
# Save full JSON classification to a file:
"$SABRINA" --workers 16 --classify my_ontology.ttl > classified.json

# Check verdict, consistency, and Lean verification status:
jq '{verdict, lean_verified, consistent: .classification.consistent, classes: (.classification.classes | length), unsat: (.classification.unsatisfiable | length)}' classified.json

# List all unsatisfiable classes:
jq '.classification.unsatisfiable' classified.json

# Inspect direct parents of a specific class IRI:
jq '.classification.direct_parents["http://example.org/Dog"]' classified.json

# List all equivalent class groups:
jq '.classification.equivalences' classified.json
```

#### Profile residual pairs during a slow classification
```bash
"$SABRINA" --workers 16 --profile-pairs --classify my_ontology.owl --summary-only 2> pairs.log | jq .
```

---

### Pattern 2: Materialize an Inferred Ontology (`--materialize`)

#### Export asserted + direct inferred axioms to Turtle, RDF/XML, or OFN
```bash
# Output format inferred from -o extension (.ttl, .owl, .ofn):
"$SABRINA" --materialize my_ontology.ttl -o my_ontology_inferred.ttl
"$SABRINA" --materialize my_ontology.ttl -o my_ontology_inferred.owl
"$SABRINA" --materialize my_ontology.ttl -o my_ontology_inferred.ofn
```

#### Export only inferred axioms (or full transitive closure)
```bash
# Inferred axioms only (great for diffing what the reasoner added):
"$SABRINA" --materialize my_ontology.ttl --inferred-only --format ttl -o inferred_only.ttl

# Full transitive SubClassOf and ClassAssertion closure:
"$SABRINA" --materialize my_ontology.ttl --all-inferred -o full_closure.owl

# With an import catalog, printing directly to stdout:
"$SABRINA" --catalog catalog-v001.xml --materialize main.ttl --inferred-only --format ofn
```

---

### Pattern 3: Explain Inconsistencies & Entailments (`--explain`)

#### Explain why an ontology is inconsistent
```bash
"$SABRINA" --explain inconsistent.ofn --max-justifications 5 | jq .
```

#### Explain why a specific axiom is entailed
Queries use **OWL 2 Functional-Style Syntax** (prefixes declared in the ontology work directly, or use full `<http://...>` IRIs):

```bash
# Subclass entailment:
"$SABRINA" --explain my_ontology.ttl \
  --query "SubClassOf(:Dog :Animal)" \
  --max-justifications 5 | jq .

# Using full IRIs (works regardless of prefixes):
"$SABRINA" --explain my_ontology.owl \
  --query "SubClassOf(<http://example.org/Dog> <http://example.org/Animal>)" | jq .

# Individual type entailment:
"$SABRINA" --explain my_ontology.ttl \
  --query "ClassAssertion(:Animal :fido)" | jq .

# Unsatisfiable class explanation (entailment of C ⊑ owl:Nothing):
"$SABRINA" --explain my_ontology.ttl \
  --query "SubClassOf(:BadClass <http://www.w3.org/2002/07/owl#Nothing>)" | jq .
```

---

### Pattern 4: Strict OWL 2 DL Validation (`--strict-owl2dl`)

```bash
"$SABRINA" --strict-owl2dl --classify my_ontology.owl --summary-only | jq .
```
If the ontology violates W3C OWL 2 DL declarations, punning rules, anonymous-individual forest constraints, or non-simple/non-regular role restrictions, SABRINA exits with code `2` and reports the exact reason in `"reason"`.

---

### Pattern 5: Consistency & Entailment Queries with Countermodels (`stdin` JSON)

Use `sabrina-ofn-query-v1` over `stdin` when you want to check consistency or ask an arbitrary entailment question and receive **concrete finite countermodel evidence** when an axiom is not entailed.

#### Inline example (consistency check — omit query)
```bash
cat <<'EOF' | "$SABRINA" | jq .
[
  "sabrina-ofn-query-v1",
  "consistency-check",
  "Prefix(:=<http://example.org/>) Ontology( SubClassOf(:Dog :Mammal) ClassAssertion(:Dog :fido) )"
]
EOF
```

#### Inline example (entailment check — with query)
```bash
cat <<'EOF' | "$SABRINA" | jq .
[
  "sabrina-ofn-query-v1",
  "entailment-check",
  "Prefix(:=<http://example.org/>) Ontology( SubClassOf(:Dog :Mammal) SubClassOf(:Mammal :Animal) ClassAssertion(:Dog :fido) )",
  "ClassAssertion(:Animal :fido)"
]
EOF
```
- Try replacing the query with `"SubClassOf(:Animal :Dog)"`: SABRINA returns `"verdict": "SENTENCE_INDEPENDENT"` along with a finite countermodel (`worlds`, `atoms`, `edges`, `nominals`, `data_edges`).

#### Querying an ontology file on disk (Python one-liner)
```bash
python3 -c '
import json, subprocess, sys
ont = open(sys.argv[1]).read()
req = ["sabrina-ofn-query-v1", sys.argv[1], ont, sys.argv[2]]
p = subprocess.run([sys.argv[3]], input=json.dumps(req), text=True, capture_output=True)
print(p.stdout)
' my_ontology.ttl "SubClassOf(:Dog :Animal)" "$SABRINA" | jq .
```
*(You can also pass `--catalog catalog-v001.xml` or `--strict-owl2dl` to `"$SABRINA"` when piping JSON on `stdin`.)*

---

### Pattern 6: ABox Realization (`sabrina-realize-v1`)

Computes direct and inferred class types for every named individual in an ontology:

```bash
python3 -c '
import json, subprocess, sys
ont = open(sys.argv[1]).read()
req = ["sabrina-realize-v1", sys.argv[1], ont]
p = subprocess.run([sys.argv[2]], input=json.dumps(req), text=True, capture_output=True)
print(p.stdout)
' my_abox.ttl "$SABRINA" | jq .
```

---

### Pattern 7: Incremental Interactive Session (`sabrina-session`)

Load a TBox once and interactively `assert`, `retract`, and `query` ABox facts via JSON-lines (one JSON object per line on `stdin`, one response per line on `stdout`):

```bash
cat <<'EOF' | "$SABRINA_SESSION"
{"cmd": "load_tbox", "id": "animals", "ofn": "Prefix(:=<http://example.org/>) Ontology( SubClassOf(:Dog :Mammal) DisjointClasses(:Dog :Cat) )"}
{"cmd": "assert", "id": "f1", "ofn": "ClassAssertion(:Dog :fido)"}
{"cmd": "query", "ofn": "ClassAssertion(:Mammal :fido)"}
{"cmd": "assert", "id": "f2", "ofn": "ClassAssertion(:Cat :fido)"}
{"cmd": "check_consistency"}
{"cmd": "retract", "id": "f2"}
{"cmd": "check_consistency"}
{"cmd": "status"}
{"cmd": "quit"}
EOF
```

Supported session commands:
- `load_tbox` (`id`, `ofn`, optional `imports` map)
- `assert` (`id`, `ofn`)
- `retract` (`id`)
- `query` (`ofn`)
- `check_consistency`
- `status`
- `quit`

---

## 5. Verdicts & Exit Codes

Every JSON response includes `"verdict"` and `"lean_verified"`:

| Verdict | Meaning |
|---|---|
| `CLASSIFIED` | Ontology classified cleanly (consistent, hierarchy computed). |
| `ENTAILED` | The queried axiom is logically entailed by the ontology. |
| `REFUTED` | The negation of the queried axiom is entailed (contradicts the ontology). |
| `SENTENCE_INDEPENDENT` | Neither the query nor its negation is entailed (a finite countermodel is returned). |
| `SATISFIABLE` | The ontology is consistent (has a model). |
| `INCONSISTENT_ONTOLOGY` | The ontology has no model (unsatisfiable). |
| `EXPLAINED` | Minimal justification(s) computed for inconsistency or entailment. |
| `NOT_ENTAILED` | With `--explain --query`: the queried axiom is not entailed. |
| `UNSUPPORTED` | Parse error, invalid CLI flag, `--strict-owl2dl` violation, or outside the admitted fragment (check `"reason"`). |

- **Exit code `0`:** Decided result (`lean_verified: true` on verified decision paths).
- **Exit code `2`:** Parse error, invalid flag, missing file, or `UNSUPPORTED` input.
