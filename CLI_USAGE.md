# SABRINA CLI Usage Guide

Practical reference for running **SABRINA** from the command line on OWL 2 DL ontologies (`.ofn`, `.ttl`, `.owl` / RDF-XML) and SWRL rules (DL-safe, bounded-successor and SWRLTab profiles).

---

## 1. Building & Binaries

Build from the repository root with Lean's `lake` (the toolchain is pinned in `lean-toolchain`):

```bash
cd sabrina-reasoner
lake build                        # sabrina-query, sabrina-session, sabrina-dev
lake build sabrina-diff-rdfxml    # optional parser self-check
```

The executables are native binaries in `.lake/build/bin/` and run directly on the host. Each GitHub release ships prebuilt binaries for Linux x86_64, macOS arm64, macOS x86_64 and Windows x86_64 (`sabrina-query-<platform>`, with `.exe` on Windows) and a `checksums.txt`. Each binary carries signed build provenance: `gh attestation verify sabrina-query-linux-x86_64 --repo TheHugoHypothesis/sabrina-reasoner` checks that it was built by the release workflow from the tagged commit (from v1.4.11 on). Linux is the most tested platform; the others pass the W3C gate in the release build.

| Binary | Purpose |
|---|---|
| `sabrina-query` | One-shot CLI: classify, materialize, explain, saturation report, and JSON requests on `stdin` (§3, §4). |
| `sabrina-session` | Incremental session server over JSON lines (Pattern 7). |
| `sabrina-dev` | Developer diagnostics; produces no answers (Pattern 8). |
| `sabrina-diff-rdfxml` | Checks that the fast RDF/XML parser agrees with the reference parser on given files. |

Set short variables for the examples below (paths relative to the repository root; quote them if your path has spaces):

```bash
SABRINA="$PWD/.lake/build/bin/sabrina-query"
SABRINA_SESSION="$PWD/.lake/build/bin/sabrina-session"
SABRINA_DEV="$PWD/.lake/build/bin/sabrina-dev"
```

---

## 2. Supported Formats & Import Resolution

- **Input syntax (auto-detected):**
  - OWL 2 Functional-Style Syntax (`.ofn`)
  - Turtle 1.1 (`.ttl`)
  - RDF/XML 1.1 (`.owl`, `.rdf`, `.xml`). Internal `<!ENTITY>` declarations are expanded up to ten times the document's size (at least 10 MB); a document that expands further is refused as a likely entity-expansion attack.
  - In every syntax, prefixed names, XML qualified names and Turtle relative IRIs are expanded up to ten times the document's size (at least 10 MB), counting each distinct name once per prefix or namespace scope; a document that expands further, such as one with a long namespace used by very many names, is refused.
  - DL-Safe SWRL rules embedded in any of the three formats
  - SQWRL queries (rules using any `http://sqwrl.stanford.edu/` built-in, such as `sqwrl:select`) are queries, not axioms: they are left out of reasoning and counted in the `ignored_sqwrl_queries` response field
  - Datatype restrictions that OWL 2 does not allow (a malformed `xsd:pattern`, a facet or a bound the datatype does not take, any facet on a datatype outside OWL 2) are read as an unknown part of the datatype they restrict; valid facets next to them still count. The answer lists them under `warnings` and has `lean_verified: false`, because it is about this reading; what is entailed under it holds in the document whatever the restriction means. The strict mode refuses such documents.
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
| `--saturation-report <file>` | Run the saturation graph (the engine behind `--strategy saturation-only`) on every named class and print diagnostic counts and timings as JSON (`sabrina-saturation-report-v1`). With `-o`, also write a TSV of source classes, statuses, and proposed subsumers. A diagnostic, not an answer. |
| `--summary-only` | With `--classify`: print only counts & verdict instead of the full class/subsumption arrays. |
| `--workers <n>` | Parallel worker threads (default: `8`; e.g., `--workers 16` on an 8-core / 16-thread CPU). |
| `--profile-pairs` | With `--classify`: emit per-pair residual candidate & settlement diagnostics on `stderr`. |
| `--materialize <file>` | Compute and export an ontology containing inferred axioms. |
| `-o <file>` / `--output <file>` | With `--materialize`: write rendered ontology to `<file>` and print JSON metadata to `stdout`. Omit to print the rendered ontology directly to `stdout`. |
| `--format <ofn\|ttl\|rdfxml>` | With `--materialize`: force output serialization format (otherwise inferred from `-o` extension or input file). RDF/XML cannot express a property IRI with no XML name at its end (such as …/r/3) or a literal with a character XML 1.0 forbids; the answer is then `UNSUPPORTED` with the reason, and Turtle or OFN must be used. |
| `--inferred-only` | With `--materialize`: omit asserted axioms and output only inferred axioms. |
| `--all-inferred` | With `--materialize`: include the full transitive `SubClassOf`, `SubObjectPropertyOf`, `SubDataPropertyOf` and `ClassAssertion` closure instead of direct parents, direct super-properties and direct types only. |
| `--types-only` | With `--materialize`: omit object and data property assertions (class assertions, sameAs and sub-properties only; comparable to realization in other reasoners). |
| `--strategy <preset>` | With `--classify` / `--materialize`: which engines may run. `default` (all), `horn-only`, `saturation-only`, `coupled-only`, `tableau-only`. The exact tableau always stays as the complete final fallback, so every preset gives the same answer; only speed differs. A non-default strategy is echoed as `"strategy"` in the JSON response. |
| `--trace` | Print structured stage events as JSON lines on `stderr` (`{"trace":"coupled.saturate","ms":391,...}`): read, parse, each engine attempt, every stage of the coupled classifier, materialization, rendering. Does not change the answer or `stdout`. For deeper diagnostics see `sabrina-dev` (`stages`, `materialize`, `saturation`, `critical`, `class`, `realfree`). |
| `--budget <key=value,...>` | Search parameters, applied on top of the preset: `sat`, `sat-levels`, `nodes`, `unsat`, `crit-abox`, `abox-refute`, `abox-refute-tries`, `warm-cache`, `tasks-per-worker`, `horn-critical-ratio`, `model-seed-max-axioms`, and `shared-seeds` / `crit-abox-seeds` (colon-separated, e.g. `shared-seeds=0:1:2`). Answers stay certified; a small budget only makes a query fall through to the next engine. |
| `--memory <size\|none>` | Memory budget for the process (e.g. `8G`, `512M`, `8GiB`; default: 95% of available RAM / cgroup room; `none` disables it). As memory fills, SABRINA drops optional caches, switches to compact checkpointed backups, runs fewer parallel searches at once, and if the budget is still exceeded exits cleanly with code `2` and `UNKNOWN` instead of being OOM-killed. Also accepted by `sabrina-session`. |
| `--explain <file>` | Compute minimal justifications (explanations) for inconsistency, or for a specific `--query` entailment. |
| `--query <ofn-axiom>` | With `--explain`: target axiom in OWL 2 Functional-Style Syntax (e.g. `"SubClassOf(:Dog :Animal)"`). |
| `--max-justifications <n\|all>` | With `--explain`: maximum number of minimal justifications to enumerate (default: `5`), or `all` for every one. The answer says whether the list is complete (`"justifications_complete"`). |
| `--catalog <file>` | Load an OASIS `catalog-v001.xml` for `owl:imports` resolution. |
| `--import-dir <dir>` | Load all ontologies in `<dir>` for `owl:imports` resolution. |
| `--dl-profile <owl2-dl\|owl2-dl-strict>` | How the OWL part is read (§3.1). Default `owl2-dl`. |
| `--strict-owl2dl` | Alias for `--dl-profile owl2-dl-strict`: enforce strict W3C OWL 2 DL syntax, declarations, and global restrictions. |
| `--swrl-profile <dl-safe\|bounded-successor\|swrltab>` | How SWRL rules are read (§3.1). Default `dl-safe`. |
| *(no file flag; reads `stdin`)* | Accept a JSON array request (`sabrina-ofn-query-v1`, `sabrina-classify-v1`, `sabrina-realize-v1`, `sabrina-materialize-v1`, `sabrina-explain-v1`, and the low-level `sabrina-sroiqd-query-v1` and `sabrina-data-consistency-v1`, see Pattern 5b). Classify and materialize requests accept a `"strategy"` object in their options object, e.g. `{"strategy": {"preset": "horn-only", "coupled": {"sat": 6000}, "engines": {"saturation": true}}}`; field names are those of the echoed `"strategy"` response object. |

### 3.1 DL and SWRL profiles

A profile chooses the semantics; `--strategy` and `--budget` only choose engines and never change an answer. Two profiles can give different answers for the same document, so both are reported in `scope`. In JSON requests put `"dl_profile"` and `"swrl_profile"` in the options object; CLI flags are the defaults for piped requests.

| Profile | Meaning |
|---|---|
| `--dl-profile owl2-dl` *(default)* | OWL 2 Direct Semantics with lenient structural checks. Inputs that break the §11.2 role restrictions (a non-simple role in a number restriction, `ObjectHasSelf` or a disjointness; an irregular role hierarchy) are still decided wherever a certificate exists: the checked models and refutations do not depend on those restrictions. Reasoning there is undecidable in general, so an input may stay `UNSUPPORTED` with the violated restriction as the reason. |
| `--dl-profile owl2-dl-strict` | Also enforce W3C §5.8.1–§5.8.2 typing/punning and the §11.2 global restrictions: a violating input is `UNSUPPORTED` before any reasoning. |
| `--swrl-profile dl-safe` *(default)* | Motik–Sattler–Studer DL-safe semantics (rule variables bind to named individuals) with the W3C `swrlb:` built-ins. Recursive successor rules (`swrlb:add(?y, ?x, 1)`) are decided by the bounded-successor reduction when it applies; other rules by eager or lazy (CEGAR) grounding. |
| `--swrl-profile bounded-successor` | The same DL-safe semantics, decided only by the verified bounded-successor reduction. Inputs outside its fragment are `UNSUPPORTED` with the admission reason, instead of using other groundings. Available in every command. |
| `--swrl-profile swrltab` | DL-safe semantics extended with the SWRLTab meta built-ins `abox:hasClass(?e, ?H)`, `tbox:isSubClassOf(?H1, ?H2)` and `tbox:isOWLClass(?H)`. Class variables range over the named classes; `hasClass` is a class atom, `isSubClassOf` means the OWL ontology *without the rules* entails the subsumption (stratified, reflexive), `isOWLClass` means a named class. Each such rule is expanded into DL-safe rules (`SWRLTab.expandRule_iff` proves the expansion equivalent); responses report `swrltab_meta_rules` and `swrltab_expanded_rules`. Not a W3C semantics. |

Under `dl-safe` and `bounded-successor`, a SWRLTab built-in is rejected by name before any grounding, with a hint to select `swrltab`. Other SWRLTab libraries have no semantics in any profile. SQWRL queries are ignored in every profile (`ignored_sqwrl_queries`).

---

## 4. Common Usage Patterns

### Inspect the saturation graph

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

# List the entailed (sub, super) pairs. Unsatisfiable classes, which are below every class, are only
# in the list above:
jq '.classification.subsumptions' classified.json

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

# Full transitive SubClassOf, SubObjectPropertyOf, SubDataPropertyOf and ClassAssertion closure:
"$SABRINA" --materialize my_ontology.ttl --all-inferred -o full_closure.owl

# With an import catalog, printing directly to stdout:
"$SABRINA" --catalog catalog-v001.xml --materialize main.ttl --inferred-only --format ofn
```

#### What is written

| Inferred axioms | Default | `--all-inferred` |
|---|---|---|
| `SubClassOf` between named classes | direct superclasses | all entailed |
| `EquivalentClasses` | yes | yes |
| Unsatisfiable classes: only `SubClassOf(C owl:Nothing)`, from which every other superclass follows | yes | yes |
| `SubObjectPropertyOf` between named object properties | direct super-properties | all entailed |
| `ClassAssertion` | direct types | all entailed types |
| `ObjectPropertyAssertion`, `DataPropertyAssertion` (omitted by `--types-only`), `SameIndividual` | all entailed | all entailed |
| `SubDataPropertyOf` | direct super-properties | all entailed |

A super-property `s` of `r` is direct when no third property `t`, equivalent to neither, has `r ⊑ t ⊑ s`; this matches what ROBOT's `reason` writes with its `SubObjectProperty` axiom generator. The same definition applies to data properties. Equivalent properties are written as sub-property axioms in both directions, and an empty data property (one below `owl:bottomDataProperty`) is below every named data property. Every `SubDataPropertyOf` written is decided exactly: `r ⊑ s` is refuted through a fresh data property below `r`, disjoint from `s`, with a value (`subData_branches_sat_iff`), and `Materialize.materializeSubDataProps_sound` proves each output entailed. Dropping indirect sub-properties loses nothing: the asserted axioms plus the default output entail the full closure (`Materialize.selectSubProperties_entails`).

**What is proved about the output.** Every written axiom is entailed. On every consistent run without rules, every entailed `SubClassOf`, `ClassAssertion` (over the named classes and individuals), `SubObjectPropertyOf`, `SubDataPropertyOf` and `SameIndividual` axiom follows from the *hierarchy facts* of the input and the output alone, whichever engine answered (`Materialize.materializeRuleFreePipeline_sound_complete`). The hierarchy facts are the named atomic axioms: `SubClassOf` and `EquivalentClasses` between named classes, `ClassAssertion` of a named class to a named individual, `SameIndividual`, and the sub- and equivalent-property axioms between named properties. So the entailed hierarchy is recovered by chaining written and asserted links (for example `A ⊑ B` and `B ⊑ C` give `A ⊑ C`), and a missing link would break the statement (`Materialize.completeness_not_vacuous`). Under `--all-inferred` the sub-data-properties are written in full. With DL-safe rules, the same holds for what the rules entail (`Materialize.materializeDLSafeSWRL_sound_complete`), with no rules needed to recover it, on every run of the proved pipeline: it needs exact concrete grounding, and declines when a sub-data-property pair read by a data rule cannot be decided (the per-pair check covers rules that copy a value into the head, with built-ins that compare one variable to a literal); an earlier route then answers. `ROADMAP.md` lists the remaining gaps.

The response field `core_complete` says whether that completeness theorem covers the run. It is `true` on every consistent run without rules, and with rules when the proved pipeline answered or, when it declines, the case search for data values nobody asserted (`"rule_reduction": "open-data-search"`, `OpenServices.openMaterialize_correct`) or the certified CEGAR route did (`"rule_reduction": "certified-cegar"`, `MaterializeCertify.materializeCertified_sound_complete`; it needs no exact concrete grounding, and declines when a probe is undecided). It is `false` with rules when all of them declined and the earlier route answered, or when the rule profile is not `dl-safe`; `completeness_unproved` then gives the reason (for example `"the concrete grounding of the rules is not exact"`, or `"a sub-property pair or an engine step was left undecided"`). Every written axiom is still entailed; `false` means only that completeness is not proved for that run, not that an axiom is known to be missing. The theorems speak of every class, property and individual that the axioms, the declarations or the rules of the document name.

The response field `assertions_complete` is `true` when the object and data property assertions are also proved complete: every entailed assertion between named individuals is written, a data value up to a literal with the same value. The coupled and ABox-abstraction engines set it when their checks pass. After any other proved route, the assertions that hold in one verified model and are not written yet are decided, and the entailed ones added (`AssertionFill.complete_correct`). This covers values no literal of the document names: an integer strictly between 4 and 6 is written as `5`. The field is `false` when no such model is found, when a check is undecided, when a value has no literal, or on the route that reports `core_complete: false`; that does not mean an assertion is known to be missing.

In `sabrina-materialize-v1` JSON requests, the options object takes `"all_inferred"` (all three closures), `"all_subclasses"`, `"all_types"`, `"all_sub_object_properties"`, `"all_sub_data_properties"`, and `"include_asserted"`, `"include_sub_object_properties"`, `"include_sub_data_properties"`, `"include_object_property_assertions"`, `"include_data_property_assertions"`, `"include_same_individuals"` (booleans).

---

### Pattern 3: Explain Inconsistencies & Entailments (`--explain`)

#### Explain why an ontology is inconsistent
```bash
"$SABRINA" --explain inconsistent.ofn --max-justifications 5 | jq .
```

`"justifications_complete": true` means the list holds every minimal justification. It is `false` when the search stopped at the limit before showing that no other exists. `--max-justifications all` has no limit and always gives a complete list, but an ontology can have exponentially many justifications, and many disjoint ones can take very long.

With SWRL rules, a justification is a minimal set of axioms and source rules. If a needed check is undecided, the answer falls back to the grounded rule instances, whose sets need not be minimal in source rules: it then reports `"lean_verified": false` and `"justifications_complete": false`.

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

### Pattern 4: Strict OWL 2 DL Validation (`--dl-profile owl2-dl-strict`)

```bash
"$SABRINA" --dl-profile owl2-dl-strict --classify my_ontology.owl --summary-only | jq .
# same as: "$SABRINA" --strict-owl2dl --classify my_ontology.owl --summary-only
```
If the ontology violates W3C OWL 2 DL declarations, punning rules, anonymous-individual forest constraints, or non-simple/non-regular role restrictions, SABRINA exits with code `2` and reports the exact reason in `"reason"`.

### Pattern 4b: Choosing a SWRL profile (`--swrl-profile`)

```bash
# Default: W3C DL-safe semantics.
"$SABRINA" --classify rules.owl --summary-only | jq '{verdict, scope, reason}'

# Only the verified bounded-successor reduction (recursive swrlb:add(?y, ?x, 1) rules):
"$SABRINA" --classify counters.owl --summary-only --swrl-profile bounded-successor | jq .

# SWRLTab meta built-ins (abox:hasClass, tbox:isSubClassOf, tbox:isOWLClass):
"$SABRINA" --materialize swrltab.owl --inferred-only --types-only --swrl-profile swrltab
```
Under the default profile, an ontology using SWRLTab built-ins is `UNSUPPORTED` with a reason naming the built-in and the profile that would accept it. See §3.1 for what each profile means.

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
*(You can also pass `--catalog catalog-v001.xml`, `--dl-profile`, `--strict-owl2dl` or `--swrl-profile` to `"$SABRINA"` when piping JSON on `stdin`; they are the defaults for the request. Inside a request, an options object such as `{"dl_profile": "owl2-dl-strict", "swrl_profile": "swrltab"}` sets them per request. Without `max_worlds` / `max_steps`, consistency and entailment requests that the EL++ fast path and the dedicated data reductions do not settle are decided by the classification engines that `--classify` uses: consistency directly (`"decision_basis": "classification-consistency-v1"`), entailment by reduction to consistency (`"consistency-reduction-v1"`: entailed exactly when the ontology plus the negated query has no model). With rules, this goes through the same rule-aware procedure as `--classify` (bounded-successor reduction, guarded grounding, lazy CEGAR). The bounded `sroiqd` search with its certificate runs only when limits are given or the engines cannot decide.)*

*(`--realize`, `--materialize` and `--explain` on rule-bearing ontologies use guarded grounding, and the bounded-successor reduction under that profile or when grounding fails on successor rules (`"rule_reduction": "bounded-successor"`). The reduction keeps every data-free entailment (class and object-property facts, subsumptions; `lowerBounded_query_entails_iff`). Each inferred data-property assertion is confirmed by rule-aware entailment. Explanations after the reduction are one justification over the original axioms and rules, minimised against complete rule-aware decisions; under `bounded-successor` they may keep axioms that subsets need to stay inside the profile.)*

---

### Pattern 5b: Low-level requests

Two request formats bypass the OWL front end and take structured JSON directly:

- `sabrina-sroiqd-query-v1`: the unified SROIQ(D) engine, for consistency and class-inclusion entailment over object, nominal, ABox and datatype constructs.
- `sabrina-data-consistency-v1`: data-only ontologies (data properties, datatypes, literals and facets). Without a certificate it solves and returns a checked one; with a `certificate` field it only checks it (`REJECTED_CERTIFICATE` if the check fails).

They are used by the tests and benchmarks; most users want `sabrina-ofn-query-v1`.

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

Load a TBox once, then `assert`, `retract`, `query`, `classify`, `realize` and `explain` against the current ABox through JSON lines: one JSON object per line on `stdin`, one response per line on `stdout`.

```bash
cat <<'EOF' | "$SABRINA_SESSION"
{"cmd": "load_tbox", "id": "animals", "ofn": "Prefix(:=<http://example.org/>) Ontology( SubClassOf(:Dog :Mammal) DisjointClasses(:Dog :Cat) )"}
{"cmd": "assert", "id": "f1", "ofn": "ClassAssertion(:Dog :fido)"}
{"cmd": "query", "ofn": "ClassAssertion(:Mammal :fido)"}
{"cmd": "assert", "id": "f2", "ofn": "ClassAssertion(:Cat :fido)"}
{"cmd": "check_consistency"}
{"cmd": "explain"}
{"cmd": "retract", "id": "f2"}
{"cmd": "check_consistency"}
{"cmd": "classify"}
{"cmd": "realize"}
{"cmd": "explain", "ofn": "ClassAssertion(:Mammal :fido)"}
{"cmd": "status"}
{"cmd": "quit"}
EOF
```

Session commands:

| Command | Fields | Result |
|---|---|---|
| `load_tbox` | `ofn` (or `ontology`): the document in any input syntax; optional `id`, `imports` (IRI → document text), `dl_profile` / `strict_owl2dl`, `swrl_profile`, `workers` (default `8`), `strategy` (same object as in JSON requests) | Replaces the session. Reports `fragment`, `mode`, `tbox_axioms`, `swrl_rules`, `ignored_sqwrl_queries`, `dl_profile`, `swrl_profile`. Built-ins with no semantics in the chosen SWRL profile are rejected here. A failed load keeps the previous session. |
| `assert` | `ofn`: one axiom; optional `id` (default `a<n>`) | Adds it to the ABox. Ids must be unique. In `el-incremental` mode reports `delta_derived_count` and `consistent_hint`. |
| `retract` | `id` | Removes that assertion (DRed retraction in `el-incremental` mode). |
| `query` | `ofn`: one axiom; optional `max_worlds`, `max_steps` | `ENTAILED`, `REFUTED`, `SENTENCE_INDEPENDENT` or `INCONSISTENT_ONTOLOGY`. Without limits, an ontology with rules is first decided by the fast DL-safe reduction on the cached prepared closure and consistency (`mode: sroiqd-swrl-fast`), as `sabrina-query` does; otherwise, or when that is undecided, by the classification engines (`mode: consistency-reduction`); on ontologies without rules, `max_worlds` / `max_steps` select the `sroiqd-cached` search with a certificate, `UNKNOWN` if it hits them. An `ENTAILED` answer of the live EL engine carries `"consistency_checked": false` until `check_consistency` has shown the active ontology consistent; an inconsistent one entails everything. |
| `check_consistency` | optional `max_worlds`, `max_steps` | `SATISFIABLE` or `INCONSISTENT_ONTOLOGY`. Without limits, decided by the classification engines (`mode: classification-consistency`), rule-aware with rules. |
| `classify` | | `CLASSIFIED` or `INCONSISTENT_ONTOLOGY` with the full hierarchy and the `engine` used. Same rule-aware procedure as `sabrina-query --classify`. |
| `realize` | | `REALIZED` or `INCONSISTENT_ONTOLOGY` with all and direct types of every named individual. |
| `explain` | optional `ofn` (entailment; omit for inconsistency), `max_justifications` (a number or `"all"`, default `5`) | `EXPLAINED`, `SATISFIABLE` or `NOT_ENTAILED`, with justifications; lowered rules are shown as the source rule. |
| `status` | | Session id, mode, counts, profiles, workers; `consistency_cached` (the cached fast consistency verdict, or `null`) and `model_cached` (whether its model is kept for queries). |
| `quit` / `exit` | | Ends the session. |

Modes: `el-incremental` when the TBox is EL++, has no rules, and every assertion is a named class or (negative) object property assertion; otherwise `sroiqd-cached`, which reuses the cached ⊥-locality index of the TBox. Rules are handled exactly as by `sabrina-query`: SQWRL queries are dropped, the SWRL profile is applied (SWRLTab expansion uses the current TBox and ABox as its base), and rules are lowered with the same guarded grounding, bounded-successor reduction and lazy CEGAR. The prepared closure (SWRL profile applied) is built once at `load_tbox` and after each `assert` / `retract`; the fast consistency verdict, with the verified model its CEGAR loop found, is cached until the next `assert` / `retract`, so repeated `check_consistency` calls and the per-query consistency check are free. A query side that the cached model satisfies, or satisfies after flipping the queried fact, needs no search. `bounded-successor` sessions answer `classify` and `check_consistency` only. Errors are objects with `"ok": false` and an `"error"` (or, for verdict-bearing commands, `"verdict": "UNSUPPORTED"` and a `"reason"`).

---

### Pattern 8: Developer diagnostics (`sabrina-dev`)

Nothing here produces answers. Each mode drives the normal pipeline with tracing on, or runs one untrusted search to show why it does or does not finish.

| Command | Shows |
|---|---|
| `sabrina-dev stages <file> [sabrina-query flags]` | Stage timings of a classification (JSON lines on `stderr`). |
| `sabrina-dev materialize <file> [flags]` | The same for `--materialize` (output discarded unless `-o`). |
| `sabrina-dev saturation <file> [-o <tsv>]` | Global saturation report (critical classes, timings). |
| `sabrina-dev critical <file> [--limit n]` | Named classes the saturation leaves critical. |
| `sabrina-dev class <file> <class IRI> [--steps n]` | Coupled search for one class at growing budgets. |
| `sabrina-dev certify <file>` | Which closure checks reject the base saturation. |
| `sabrina-dev critabox <file>` | Critical-ABox model candidates and why their grafts fail (`SABRINA_DEV_INDS`, `SABRINA_DEV_PAIRS`, `SABRINA_DEV_CLASSES` refine it). |
| `sabrina-dev pair <file> <A IRI> <B IRI>` | SAT search and refutation prover on `A ⊓ ¬B` at growing budgets. |
| `sabrina-dev concepts <file> <id>...` | Interned concepts by id. |
| `sabrina-dev paths <file> [--sat]` | Role-chain automaton and path-fact diagnostics. |
| `sabrina-dev realfree <file> [catalog]` | Axioms that keep answers from carrying over to `owl:real` semantics. |
| `sabrina-dev elnorm <file>` | EL++ normalization of the EL axioms: fold vs. freshness-check time. |

---

## 5. Verdicts & Exit Codes

Every `sabrina-query` response includes `"verdict"` and `"lean_verified"` (session responses use `"ok"` plus a `"verdict"` on verdict-bearing commands). `"lean_verified": true` is written only together with a proof of what the verdict says about the parsed document (after SQWRL queries are dropped and the SWRL profile is applied); an answer without a theorem says `false`:

| Verdict | Meaning |
|---|---|
| `CLASSIFIED` | Ontology classified cleanly (consistent, hierarchy computed). |
| `REALIZED` | Realization computed (consistent; types of every named individual). |
| `MATERIALIZED` | Inferred ontology rendered. |
| `ENTAILED` | The queried axiom is logically entailed by the ontology. |
| `REFUTED` | The negation of the queried axiom is entailed (contradicts the ontology). |
| `SENTENCE_INDEPENDENT` | Neither the query nor its negation is entailed (a finite countermodel is returned). |
| `SATISFIABLE` | The ontology is consistent (has a model). |
| `INCONSISTENT_ONTOLOGY` | The ontology has no model (unsatisfiable). |
| `EXPLAINED` | Minimal justification(s) computed for inconsistency or entailment. |
| `NOT_ENTAILED` | With `--explain --query`: the queried axiom is not entailed. |
| `UNKNOWN` | Undecided: a SROIQ(D) search with user-given limits (`max_worlds` / `max_steps`) in `sabrina-ofn-query-v1` or `sabrina-session` ran out; or a `dl-safe` rule reads data values that are not asserted, so its grounding is not exact, and the exact search is undecided. The grounded ontology is then weaker than the real one: entailed and inconsistent verdicts are still returned, but "not entailed", "consistent", a classification or a realization could be wrong and are not (`reason` says so). Not a certified answer. |
| `REJECTED` | An engine produced evidence that the Kernel checker refused; nothing is reported as true. Please report it. (`REJECTED_CERTIFICATE` in `sabrina-data-consistency-v1`: a supplied certificate failed.) |
| `UNSUPPORTED` | Parse error, invalid flag or profile, strict-profile violation, a built-in without semantics in the chosen SWRL profile, or input outside the admitted fragment (check `"reason"`). |

`"text_verified"` is `true` on document answers exactly when the proof behind `lean_verified: true` also covers reading the raw `.ofn` input text under the independent W3C grammar specification (`FunctionalSyntaxSpec.Reads`, via `Claim.ofText` and `FunctionalSyntaxFast.parseDocumentWithId_sound`): a self-contained `.ofn` document with no `Import(...)`, no rewritten invalid restrictions, no dropped SQWRL queries, no SWRLTab expansion, and (in `sabrina-session`) no active assertions on top of the loaded TBox. On RDF/XML, Turtle, multi-file imports, or modified documents it is `false`.

`"real_semantics_certified"` is `true` exactly when the answer is proved for the official semantics: the OWL 2 datatype map, including the real numbers in `owl:real` (`realDatatypeMap`), and the SWRL built-ins `realBuiltinSem`. Without rules every proved answer is. With rules it needs only DL-safe rules whose built-ins occur in bodies, and data variables that are each bound, either as the value of a body data property atom (other than `owl:topDataProperty`) or as the output (first argument) of a functional built-in such as `swrlb:add`, or of `swrlb:equal`, whose other arguments are bound. The ontology may use `owl:real`, `owl:topDataProperty` and datatype definitions; only when a rule reads data values that need not be asserted must it be free of `owl:real` and `owl:topDataProperty` once its datatype definitions are unfolded. `"swrl_grounding_exact"` (rules only) is `false` when a rule reads data values that need not be asserted and the answer was not proved another way. `sabrina-dev realfree <file> [catalog]` lists the axioms outside the rule theorems for such values. `sabrina-session` also reports both on `load_tbox` and in the status response, there for the loaded ontology.

Responses also carry `"scope"` (`semantics`, `id`, `dl_profile`, `swrl_profile`) and, where relevant, `swrl_rules`, `ignored_sqwrl_queries`, `warnings`, `swrltab_meta_rules` / `swrltab_expanded_rules` and a non-default `"strategy"`.

- **Exit code `0`:** Decided result (`lean_verified: true` on verified decision paths).
- **Exit code `1`:** `REJECTED`, or `--materialize` on an inconsistent ontology (nothing to render).
- **Exit code `2`:** Parse error, invalid flag, missing file, `UNKNOWN`, or `UNSUPPORTED` input.
