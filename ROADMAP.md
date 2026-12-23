# Roadmap

SABRINA is a Lean 4 OWL 2 DL and DL-safe SWRL reasoner. Every module builds with zero `sorry` and only `propext`, `Classical.choice` and `Quot.sound` (`scripts/verify_axioms.py`). [ARCHITECTURE.md](ARCHITECTURE.md) describes the layers and the trust boundary; [CHANGELOG.md](CHANGELOG.md) records what has landed. This file lists only what remains.

## Current state (main, after v1.4.12 / d06d349)

- **Pipeline:** parallel EL++ completion (including compact simple-ABox separation), certified EL-Core ⊥-locality modular classification with positive-monotone object-property erasure (`ELCoreModular.lean`), certified log-checked global saturation coupled with a per-class tableau (`classifyCoupledOrSeed`, with opt-in `P-ABS2` binary absorption via `useBinaryAbsorption := false`), Horn-SHIQ, and exact per-class SROIQ(D) tableau on ⊥-modules as complete fallback. Classification, realization, and materialization use certified ABox abstraction with summary nodes and clash-guided lazy refinement (`ABoxAbstraction.lean`) on large ABoxes. Critical-ABox search uses incremental `ban`/`critNomRoot`/`sDist` setup, deferred chain propagation during seeding, and live `SatState` warm-starting across rounds. DL-safe SWRL uses concrete grounding, data-value CEGAR with per-instance symbolic roll-up, and a proved bounded-successor fragment. Sessions combine incremental EL++ and OWL 2 RL + SWRL DRed lower bounds with a cached witness pool and model patching.
- **Official semantics (`realDatatypeMap` / `realBuiltinSem`):** end-to-end theorems cover **every** rule-free OWL 2 DL ontology and query unconditionally (`satisfiable_real_iff_all`, `entails_real_iff_all`, `RealAgree.universal`, `materializeOntologyRuntime_sound_all` — including `owl:real`, custom datatypes, `xsd:pattern`, `rdf:langRange`, `owl:topDataProperty`, `DatatypeDefinition`, `HasKey`, and anonymous individuals), and SWRL consistency, queries, and unrestricted `--classify` (`classifyWithRulesV_unrestricted_correct`) with DL-safe rules: on every ontology where the concrete grounding is exact (`satisfiableWithRules_real_iff_ground`), and where rules read data values nobody asserted, with real-safe rules on ontologies that are real-free once their datatype definitions are unfolded (`unfoldRuled_sat_iff`).
- **Materialization:** every written axiom is proved entailed. Sub-classes, types, same individuals, sub-object-properties and sub-data-properties are proved complete over the hierarchy facts of the input and the output (non-vacuous: `completeness_not_vacuous`) on every consistent rule-free run, and with DL-safe rules on the proved pipeline (exact grounding, `materializeDLSafeSWRL_sound_complete`), on the case search for data values nobody asserted (`openMaterialize_correct`) and on the certified CEGAR route (any grounding, `materializeCertified_sound_complete`). Property assertions are proved complete when the response says `assertions_complete: true`; what an engine leaves open is decided against a verified model (`AssertionFill.complete_correct`).
- **Platforms:** release binaries for Linux x86_64, macOS arm64 and x86_64, and Windows x86_64, each tested in CI with the W3C gate.
- **Benchmarks (60 s, 16 workers, `2026-12-20-ee7143e-full-1937` on default non-PGO build; 63 known timeouts carried over from `2026-12-15`):** **1,856 / 1,920 (96.67%)** on the full ORE 2015 classification corpus (**1,854** Lean-verified), and **1,869 / 1,936** including 16 modern OBO releases (`sio.owl` no longer in corpus; Konclude 0.7.0: 1,904 / 1,920 ORE; head-to-head: both 1,863, only SABRINA 6, only Konclude 53, neither 14; SABRINA faster on 603/1,863, geomean 0.77×, summed wall 2,673.9 s vs. 1,299.0 s). Summed wall time on the 1,869 decided runs dropped 2,866.7 s → **2,724.7 s (−5.0%)** vs. `2026-12-19-33c25cb-full-1937`, with max peak RSS 11,228 → 10,736 MiB. In single 60 s checks, `ore_ont_3087` and `ore_ont_7557` dropped from 21.4/24.7 GiB to 5.7/5.3 GiB peak RSS (still timing out at 60 s).
- **Parsers:** byte-level OFN (parallel above 1 MiB) and Turtle readers with shared IRIs, and a streaming RDF/XML reader (with per-`xml:base` resolution caching), each with a reference reader for differential tests. The W3C RDF 1.1 Turtle (313/313) and RDF/XML (166/166) syntax suites pass in full; the OWL 2 test cases agree across syntaxes and readers except for 10 errors in the test documents; round-trip, metamorphic and fuzzing checks (`--count-only` to avoid output-rendering OOM) run in CI and nightly (benchmarks/parser-conformance/README.md). No undecided ontology is bound by parsing: the largest, `ore_ont_10926` (584 MB), is read in 1.1 s and parsed in 1.5 s.
- **Gates:** `lake build`, `lake build SabrinaTests`, `verify_axioms.py`, `check_layers.py`, `check_trust.py`, `check_doc_names.py`, W3C conformance 44/44 (full approved suite: 350/350, 0 wrong, 347 Lean-verified), and `regression_gate.py` (18 canaries).

## Open gaps in the guarantee

All rule-free OWL 2 DL decision gaps are closed. What is not proved:

1. **SWRL rules outside the certified fragment:** rules that read data values nobody asserted next to `owl:real` or `owl:topDataProperty` (item 3), non-`dl-safe` profiles (`swrltab`, `bounded-successor`), unbound data variables and built-ins in heads (both `UNSUPPORTED`), temporal built-ins, and unbounded value generation (e.g., non-functional `swrlb:add` chains). Responses there set `real_semantics_certified: false` or `lean_verified: false`.
2. **Completeness of `--materialize`, what is left.** Sub-classes, types, same individuals and sub-properties are proved complete on every consistent rule-free run and on the proved routes with DL-safe rules (`materializeRuleFreePipeline_sound_complete`, `materializeDLSafeSWRL_sound_complete`, `openMaterialize_correct`, `materializeCertified_sound_complete`). Open:
   1. **Property assertions where a check is undecided.** `AssertionFill.complete` needs a verified model and a decided consistency check for each candidate; otherwise the response says `assertions_complete: false`. No consistent ontology under 1.5 MB in the sampled ORE runs is left in this state.
   2. **Sub-data-property pairs under rules with two-variable built-ins.** `subDataRuleCheck` decides them with the case search (`openDecide`), which covers comparisons and arithmetic on two variables; `subDataRuleRepCheck` is the fallback. Pairs the search leaves undecided (gap 3) still decline.
   3. **`owl:real` and non-real-safe built-ins** in the sub-data check, which runs only on inputs that are real-free once datatype definitions are unfolded, with real-safe built-ins. A pair left undecided there sets `core_complete: false`. Missing: item 3 for `owl:real`, since the check adds a value nobody asserted.
   4. **Other rule profiles.** `swrltab` and `bounded-successor` use `materializeLoweredRules`, which is proved sound (`materializeLoweredRules_sound`) but not complete, so they report `core_complete: false`. Missing: running `swrltab` through the proved pipeline after its rules are expanded, and for `bounded-successor` completeness for the axiom kinds its reduction does not transfer (`boundedTransfers`).
   5. **Cost on the certified CEGAR route:** same-individual candidates grow with the square of the individuals (`ore_ont_7345`: 57 s for 4.9 million candidates), and `ore_ont_15063` stays over 60 s in the rule-free pipeline itself.

   Runs not covered by a theorem say so: `core_complete: false`, with `completeness_unproved` naming why.
3. **Data values nobody asserted, what is left.** Consistency, queries, classification, realization and materialization are exact where the case search decides them (`openDecide_sat_sound`, `openDecide_unsat_sound`, `openClassify_correct`, `openRealize_correct`, `openMaterialize_correct`). `symDecide` (`SymSearch.lean`) names the values nobody asserted and splits on their relations; linear integer and rational arithmetic (`Linear.refute_sound`), bounds on products, `abs`/`floor`/`ceiling` and the order of numbers and strings refute a case for all values at once (`theory_sound`). Left undecided:
   - rules that keep generating values, such as a non-functional `p(x, v) → p(x, v + 1)`: they can encode a counter machine, so no search decides all of them. The search stops after `namedSteps`; the older routes then run, and can run for very long;
   - facts that need more than linear consequences of a product (no integer has the square 2), or the order of values other than numbers and strings (dates) or string functions of unknown strings.

   The older routes then answer only what fewer rule instances can show (entailed, inconsistent), with `lean_verified: false`, and `UNKNOWN` otherwise. The case search needs real-safe built-ins and an ontology without `owl:real` and `owl:topDataProperty`; datatype definitions are unfolded first. With `owl:real`, `datatypeMap` has witnesses in place of the irrational numbers, which built-ins do not compare as `realBuiltinSem` compares the numbers, so answers for one map do not carry over. Missing for rules without built-ins: `exists_real_model_equiv` and `exists_rat_model_equiv` stating how they relate data values, not only that they keep the axioms. Under `swrltab` (meta built-ins) and with temporal built-ins there is no official semantics to check against, so the lowering's answer is returned, flagged.
4. **The parsers are trusted and tested, not proved.** Every theorem is stated over the parsed `Ontology`, so a parser that reads a document as a different ontology changes the question without any proof noticing. See "Parser assurance" below.

## Next steps

1. **Close the 67 undecided ontologies** (64 ORE 2015 ontologies and `pato`, `uberon-ext`, `go-plus`), run alone at 60 s with 16 workers and a 16 GB memory cap, with tracing on. Konclude decides 53 of them (median 4.3 s); the other 14, including the three OBO releases, defeat it too. Groups, by the stage that takes the time (the stage after the last trace marker), with the modules that address them:

   | Group | Count (Konclude) | Ontologies (`ore_ont_` omitted) | Modules |
   |---|---|---|---|
   | **Large critical ABoxes and memory** in the coupled engine: critical-ABox search (6), core model build (4), per-class phase (3). Incremental `ban`/`critNomRoot`/`sDist`, deferred chain seeding, and live `SatState` warm-starting landed (`ee7143e`, `d06d349`), cutting `3087` and `7557` 60 s peak RSS to 5.7/5.3 GiB (from 21.4/24.7 GiB), `8480` to 11.6 s, and `16315` to 32.5 s; round 1 `seed_dist` on `3087` dropped from >11.5 s to 5.6 s, but round 1 search still exceeds 60 s. Remaining: speed up round 1 search (e.g. avoid re-scanning unchanged roots / redundant nominal propagation), cut the graft kernel certificate check (8–12 s), and fix `12451` (SWRL) | 13 (13) | crit-ABox: 3087, 15846, 7557, 1199, 10568, 12451 (SWRL, still out of memory); core: 1270, 16286, 1886, 7646; per-class: 11270, 12128, 13242 | `E-CPL` |
   | **Saturation too slow** (`coupled.saturate`, then `sat_check` and `certify_ctx`). Three ELHIF+transitive ontologies are Horn yet saturate for 23 s where Konclude takes 5 s. 10926 and 7192 (584 and 552 MB) stop in `certify_ctx` | 13 (9) | `uberon-ext`, 7361, 9724, 14572, 9663, 4669, 10621, 7192, 10926, 4796, 3794, 9835, 15687 | `E-SAT` (`PathConsequences` on role-absorbed chain-affected universals), `P-HCORE` / `E-HORN` for the Horn ones |
   | **Shared models fail**, then the per-class fallback runs out of time; mostly ALCHIQ+chain+transitive, 4–25 MB | 12 (11) | `pato`, 14817, 11629, 9855, 1028, 15074, 11695, 7914, 6627, 9791, 13229, 5162 | `H-MERGE`, `H-CACHE`, `C-KP` |
   | **Critical ABox too slow** (seeds, rounds, per-class tests) | 8 (4) | 1066, 15695, 2574, 14551, 5548, 11553, 11196, 10838 | `E-CPL` |
   | **Small ontologies stuck in the tableau** (all < 2 MB except two; nominals, number restrictions, datatypes) | 11 (10) | `tableau.class`: 778, 934, 6298, 4903, 6134, 3080; canonical model: 8250, 2738, 2874; per-class: 11647, 12432 | `E-HYP`, `P-ABS2`, `P-ABSN`, `H-NOM` |
   | **Core build or normalization too slow** | 6 (3) | `go-plus`, 10949, 3215, 1194, 5753, 20 | `E-CPL` (profile first) |
   | **Refused:** a SWRLTab built-in (`10860`), outside the exact classification fragment because of datatypes (`12955`, `9600`, `13129`) | 4 (3) | 10860, 12955, 9600, 13129 | exact fragment |
   
   **Order:** (a) memory and speed of the critical ABox and the core build in `E-CPL`: 27 ontologies across the first, fourth and sixth groups, starting with the five larger critical ABoxes; (b) saturation, and routing the Horn ontologies to `E-HORN`: 13; (c) shared models: 12; (d) the small tableau cases: 11; (e) the 4 refusals.
2. **Checkpointing:** persist the saturation graph and checked evidence so large sessions can re-verify and resume without re-saturating.
3. **General value-generating SWRL rules & binary data CSP constraints:** extend `DataCSP` with binary value constraints (`=`, `<`, `≤`, `x = y + c`) and generalize value-generation termination beyond the bounded-successor fragment.
4. **Platforms:** run the regression gate per platform (it needs the benchmark corpus and POSIX timing), add a Linux arm64 build (`ubuntu-24.04-arm`) to `.github/workflows/build-binaries.yml`, and decide whether CI on pull requests should build all platforms or only the release.
5. **Rerun the benchmark corpus** on main with `-R -K release=true` (ThinLTO + PGO) including the 63 known timeouts (to check whether `3087`/`7557`/`1199`/`10568`/`15846` and the other `E-CPL` cases cross the 60 s mark), then release.
6. **Parser assurance and speed:** see below.

## Parser assurance

The readers (OFN, RDF/XML reference and streaming, Turtle) and the RDF-to-OWL mapping are about 7,800 lines, mostly `partial def`, in the trusted computing base. They are checked by conformance gates, round-trip and metamorphic tests and fuzzing, on every push and nightly (benchmarks/parser-conformance/README.md, which also lists the results and the known failures). Remaining:

1. **A week of nightly runs that find nothing new.** Each finding, once fixed, becomes a fixture in packages/sabrina/tests/data/parser.
2. **Coverage-guided fuzzing (optional).** Lean compiles to C, so the harness could be built with AFL++ or libFuzzer instrumentation; black-box mutation found nothing new after the first 5 000 mutants.
3. **Proofs, where they pay (later).** Fuzzing finds bugs but proves nothing. Two steps would move parts of the parser out of the trusted base: (a) a proved printer-parser round trip for OFN, `parseAxiom (renderAxiom a) = some a` for every axiom, which needs the OFN reader rewritten without `partial def` (fuel or well-founded recursion on the input length); it shows the reader inverts the printer, not that it reads every valid document correctly; (b) a grammar for the OFN subset SABRINA accepts, with the reader proved sound against it. The RDF side stays tested, not proved: the mapping is large and its specification is a table of triple patterns.

## Parser speed

No ontology in the corpus is bound by parsing (largest: `ore_ont_10926`, 584 MB, read 1.1 s and parsed 1.5 s with 16 workers). Remaining, by expected gain:

1. **Numeric IRI ids throughout the reasoner.** Every engine hashes and compares full IRI strings; ids assigned at parse time remove that cost everywhere, but touch every engine.
2. **Parallel Turtle and RDF/XML reading.** Only the OFN reader splits a document across workers; large RDF inputs (`go-basic.owl`, 118 MB: about 3 s) are read on one thread.

## Modular technique architecture

Every reasoning technique becomes a separate module with a code, and a router in `Strategy/` assembles a pipeline per ontology. **Modules propose, the Kernel decides:** every module is untrusted and its output is accepted only through a proved checker, so a module that is wrong, slow or missing can cost an answer but never make one wrong.

| Kind | Code | Role | Location |
|---|---|---|---|
| Preprocessors | `P-` | Rewrite the ontology before reasoning (absorption, splitting, normalization) | `Frontend/Preprocess/` |
| Engines | `E-` | Decide and emit evidence (model, refutation, hierarchy certificate) | `Engines/<Name>/` |
| Search heuristics | `H-` | Plug into the tableau search (branching order, caching, learning, blocking) | `Calculi/Tableau/SROIQD/Search/Heuristics/` |
| Classification strategies | `C-` | Organize subsumption tests and decide which to skip | `Procedures/Classification/` |
| Certificate formats | `K-` | An evidence format and its proved checker; the only kind that needs proofs | `Kernel/` |

Each kind has one small interface, so a new module is one file. For engines:

```lean
structure EngineSpec where
  code    : String                              -- "E-HYP"
  applies : Features → Bool                     -- router hint
  run     : Problem → Budget → Option Evidence  -- untrusted; checked by the matching `K-` checker
```

A preprocessor changes the problem, so each `P-` module declares how it stays sound: either its evidence is checked against the original ontology, or the rewrite is proved to preserve satisfiability.

**Existing modules (codes to assign):**

| Code | Module |
|---|---|
| `E-EL` | Parallel EL++ saturation (`ParallelEL`) |
| `E-HORN` | Horn-SHIQ consequence-based saturation and canonical model |
| `E-SAT` | Saturation graph |
| `E-CPL` | Coupled saturation + critical ABox |
| `E-TAB` | Checked SROIQ(D) tableau (`propose`) |
| `E-EXACT` | Exact kernel decider (last resort) |
| `P-ABS1` | Lazy unfolding / basic absorption |
| `P-ROLE` | Role absorption |
| `P-MOD` | ⊥-locality modules, EL-core split |
| `P-PARSE` | Byte-level, IRI-sharing OFN (parallel) and Turtle readers |
| `H-SF` | Successors-first rule ordering |
| `H-NOM` | Nominal semantic branching and propagation |
| `H-BJ` | Backjumping and clash learning |
| `H-BLK` | Pairwise, subset and anywhere blocking |
| `C-ET` | Enhanced traversal |
| `C-KP0` | Possible subsumers from the first model |
| `C-SAND` | Lower/upper-bound sandwich (ABox only) |
| `K-MODEL` | Model checker (`checkModel`) |
| `K-REF` | Refutation replay (`checkEvidence`) |
| `K-ELCERT` | EL certificate (`checkCertSound`, `checkCanonicalModel`) |

**Candidate modules from the literature:**

| Code | Module | Targets | Source |
|---|---|---|---|
| `E-HYP` | Hypertableau (DL-clauses, anywhere blocking) | Hard single tests, disjunction blow-up | Motik, Shearer, Horrocks (HermiT) |
| `E-CBX` | Consequence-based reasoning for SRIQ, nominal extension | Expressive ontologies without heavy nominals | Bate et al. (Sequoia); Tena Cucala et al. |
| `P-ABS2` | Binary absorption (**landed, opt-in:** `BinaryAbsorption.lean`, `useBinaryAbsorption := false`) | Disjunctions from general axioms | Steigmiller, Glimm, Liebig |
| `P-ABSN` | Nominal absorption | Nominal merging (e.g. W3C `description-logic-501/502`) | Steigmiller, Glimm, Liebig |
| `H-CACHE` | Satisfiability/unsatisfiability caching across tests | Many similar tests | Konclude |
| `H-MERGE` | Model and pseudo-model merging | Many satisfiable tests | Konclude, FaCT++ |
| `H-VSIDS` | Activity-based branching and restarts | SAT-like hardness | CDCL / DPLL(T) for DLs (Sebastiani, Vescovi) |
| `C-KP` | Full known/possible-subsumer loop over every model found | Too many subsumption tests | Glimm, Horrocks, Motik, Shearer, Stoilos (2012) |
| `C-BND` | Lower/upper-bound TBox classification | Large ontologies with a small hard part | PAGOdA (Zhou et al.); MORe, Chainsaw |
| `K-HINT` | Hinted (LRAT-style) refutation certificates, small proofs | Checker cost as engines get faster | DRAT/LRAT, `cake_lpr`; Alrabbaa, Baader, Borgwardt, Koopmann, Kovtunova |

References are to be checked against the literature before they are cited.

**Modularity candidates (`P-` modules).** SABRINA's modules are syntactic ⊥-locality modules (`Locality.lean`, `extractBotModule`) and the EL-core split (`ELCoreModular.lean`); no ⊤-locality exists yet. Assessment of the candidates:

| Code | Technique | Fit and caveats | Effort | Priority |
|---|---|---|---|---|
| `P-HCORE` | Horn-SHIQ core split: generalize `ELCoreModular` so the Horn part goes to `E-HORN` and only the non-Horn residual to `E-CPL` (MORe-style, Armas Romero et al.) | `E-HORN` already exists, verified. The EL split theorems (`validBotModule_of_el_split`, `elLocal_unsat_iff`) are EL-specific, so the proof is a generalization, not a swap of engines. The diagnosis found few Horn ontologies among the undecided ones (three ELHIF+transitive in the saturation group, three more elsewhere); most are ALCHIQ or ALCHOIF with chains. | Medium | Medium |
| `P-AD` | Atomic decomposition (Del Vescovo, Parsia, Sattler, Schneider) | Amortizes the repeated per-class ⊥-module extraction in the tableau fallback and exposes independent parts for parallel classification. The kernel only checks that each extracted module is ⊥-local, as today. Building the decomposition costs one module extraction per axiom, which may be too slow on the 40–584 MB ontologies; measure first. | Low–medium | Medium |
| `P-STAR` | ⊤⊥\*-locality (STAR) modules (Sattler, Schneider, Zakharyaschev) | Modules are no larger than ⊥-modules, but they preserve entailments only over the given signature: a module for `{A}` does not keep `A`'s superclasses outside the signature, which is why classifiers use ⊥-modules. Useful for single entailment queries (`--query`) and pairwise subsumption tests, not for per-class classification. The ⊤-locality soundness proof is the dual of the ⊥ one; the alternating fixpoint adds work. | Low–medium | Medium (queries) |
| `P-COND` | Conditioned / Datalog-based semantic locality (e.g. Armas Romero, Kaminski, Cuenca Grau, Horrocks) | Prunes axioms already settled by the EL core. Refutations and subsumptions found on a subset hold for the full ontology (monotonicity); models and non-subsumptions do not and must be checked against the full ontology. Since most answers in `pato`/`go-plus` are non-subsumptions, the gain there is unproven; the blow-up is in saturation (`PathConsequences`), not module size. | Medium | Low until profiled |
| `P-FORGET` | Uniform interpolation / forgetting (LETHE; Koopmann, Schmidt) | Interpolants can be much larger than the input or need fixpoint operators. Only the sound direction fits: derived interface axioms strengthen the lower bound of `C-BND`, each justified by an existing certificate. | High | Research |

**Benefits:** every answer records the modules that produced it (`engine`, heuristics used); toggling modules through `Strategy` presets yields the ablation table for the paper; diagnosis groups and fixes share the same codes; modules can be developed independently without touching the trusted core.

**Order:** (1) scaffolding: interfaces, router, codes for existing modules, no behaviour change; (2) new modules in the order given by the diagnosis (Next steps, item 1).

**Not planned:** a CUDA EL engine. Measured on the slowest EL ontologies, saturation is 1–5% of wall time (e.g. `ore_ont_15059`: 0.28 s of 23 s, parsing 16 s), and the trusted CPU checks must still read every derived fact. GPUs fit large-ABox materialization and learned search guidance (an untrusted `H-` module), not EL saturation.

## Open architecture

The module architecture above makes SABRINA modular inside one code base. The aim goes further: an open architecture where anyone can plug in a different algorithm for any phase of the pipeline (preprocessing, saturation, search, classification, materialization) and measure it, so SABRINA becomes an entry point for testing new reasoning algorithms. The trust boundary is what makes this safe: every module is untrusted and the Kernel checks its output, so a plugged-in algorithm can cost an answer but never make one wrong, and the exact decider stays as the complete fallback. In other reasoners, replacing a component risks wrong answers; here it does not.

**Current state.** The principle ("modules propose, the Kernel decides"), the five module kinds and their codes are designed above but not built. Today `Strategy` (`Strategy/Config.lean`) is a record of on/off flags with five presets, and the order of each pipeline is fixed in code (for example the engine chain in `swrlEngine` or `materializeRuleFreePipeline`). Soundness is already independent of the engines. Completeness is not: the `--materialize` completeness theorems rest on per-engine proofs (`coupledMaterializeWith_complete`, `materializeWithAbstractionRuntime_complete`, `materializeOntologyRuntime_core_complete`), so a new engine would need its own proof.

**What the open architecture needs:**

1. **Evidence formats as the public contract.** The stable interface is the evidence the Kernel accepts, not the engine: a model (`K-MODEL`), a refutation (`K-REF`), an EL/hierarchy certificate (`K-ELCERT`), a saturation log, and later hinted proofs (`K-HINT`). Any algorithm that emits one of these plugs in, whatever it does internally. A new kind of algorithm whose result no format expresses (e.g. a consequence-based derivation) adds one `K-` checker; that is the only place a contributor writes proofs. Formats get versions so third-party modules keep working.
2. **Completeness checked from answers, not proved per engine.** The Kernel checks that every candidate answer is settled, either by a certificate that it is entailed or by a checked model that refutes it; completeness then follows from the check, and engines need no proofs. SABRINA already does this in places: `subMissingFrom` / `typeMissingFrom` repair what untrusted direct filters lose, sub-object-properties and same individuals are kept unless a checked model refutes them (`materializeSubProps_complete`, `materializeSameInds_complete`), the coupled engine's property-assertion checks (`coupledMatChecked_complete`), and `subDataRuleCheck` for sub-data-properties under rules. The work is to make this the rule for every category and phase, then restate the top-level theorems over the coverage checks instead of over named engines.
3. **Plugins in any language.** Lean cannot load compiled code at run time, so a Lean module means a rebuild. An external protocol removes this: SABRINA sends a problem (normalized ontology or subproblem, signature, budget) to an external process, which answers with serialized evidence that the Kernel parses and checks (as SAT solvers do with DRAT/LRAT). Modules can then be written in C++, Rust, Python or for GPUs. Existing reasoners such as Konclude can plug in as untrusted hint sources (for example a hierarchy that decides which tests to run), never as trusted answers.
4. **An interface for every phase.** Named phases with typed data between them: parse → normalize / absorb (`P-`) → module extraction (`P-MOD`, `P-AD`, `P-STAR`) → saturation (`E-EL`, `E-HORN`, `E-SAT`) → decision and search (`E-CPL`, `E-TAB`, `E-HYP`, with `H-` hooks) → classification strategy (`C-`) → certificate check (`K-`) → post-processing (direct filters, materialization output). Search heuristics need a stable hook API inside the tableau (branch choice, caching, blocking), which today is wired into `propose`.
5. **Strategy as data.** A pipeline description (which module runs in each phase, in what order, with what budget) replaces the flags record and can be read from a configuration file, so a pipeline is composed without recompiling. A learned router can then choose a pipeline per ontology from its features.
6. **A contributor harness.** One command runs a module or pipeline on fixed corpora (ORE 2015, W3C, OBO) and reports, per phase, answers gained or lost, wall time, memory and checker cost against the default pipeline. Every answer already records the modules that produced it; the harness turns this into the ablation and comparison tables.

**Limits.** Checking costs time: as engines get faster, the checker can dominate, so formats must stay compact (`K-HINT`). The formats bound what fits without proof work. Heuristic hooks couple more tightly than engines. The complete fallback cannot be swapped out, since it is what guarantees an answer.

**Order:** after the diagnosis and the scaffolding of the module architecture: (1) phase interfaces and strategy as data; (2) restate completeness over coverage checks, category by category; (3) the external evidence protocol and its parser; (4) the contributor harness.
5. **`--explain` where a datatype loses its definition:** the search for minimal sets also tries the axioms without a `DatatypeDefinition`, where the datatype is any set of values. `freeSolve` (`Services/Explain/FreeDatatypes.lean`) decides that by trying definitions and by cases, but some questions stay open and make the answer `UNSUPPORTED`: counting values in such a datatype (at most one value of `p`, one in `T` and one in the complement of `T`), and mostly questions that need cases on more than six such datatypes or on more than ten literals. Missing: a decision procedure for data constraints over undefined datatypes.

## Known issues

- **RDF/XML entity expansion:** a document whose declared entities expand to more than ten times its size and more than 10 MB is refused, as a likely entity-expansion attack.
- **IRI expansion:** a document whose prefixed names, XML qualified names and Turtle relative IRIs expand to more than ten times its size and more than 10 MB is refused (`iriExpansionBudget`), in every reader. Each expansion counts once per prefix or namespace scope.
- **Unresolved imports are fatal:** an `owl:imports` that no `--catalog` or `--import-dir` resolves ends the run with `missing imported ontology` (the corpus's QUDT source file); there is no option to reason without the missing ontology, as the OWL API and Konclude offer.
- **The `sio` canary is skipped:** `sio.owl` is not in the benchmark corpus, so `regression_gate.py` runs 17 of its 18 canaries and reports the other as `SKIP`.
- **RDF/XML output limits:** `--materialize --format rdfxml` answers `UNSUPPORTED` (with the reason) when a property IRI has no XML name at its end (…/r/3) or a literal holds a character XML 1.0 forbids; Turtle and Functional-Style Syntax express every ontology.
- **`DataComplementOf(rdfs:Literal)` is slow:** the time to refute a datatype defined as this empty range grows about fivefold for every two further individuals (2.6 s with eight, interpreted). `DataOneOf()` without values takes 2 ms.
- **Unproved answers under inexact concrete grounding:** see "Open gaps in the guarantee", item 3.
- **Data-literal disjunctions in the tableau:** grounded DL-safe SWRL instances (`{a} ⊓ ∃p.D ⊓ q=v ⊑ C`) become disjunctions over data constraints at one node, which `E-TAB` explores branch by branch until its budget runs out, while the exact data solver answers in milliseconds (W3C gate `SWRL-001`: 19.6 s, of which two tableau runs take 6.4 s each). Candidate `H-DATA`: propagate data constraints before splitting, or route such problems to the exact solver first.
- 3 modern OBO classification timeouts at 60 s (`pato`, `uberon-ext`, `go-plus`; Konclude also times out).
- 4 `UNSUPPORTED` in the full ORE 2015 corpus (`ore_ont_10860`: SWRLTab class variables under `dl-safe`, Konclude also fails; `ore_ont_9600`, `ore_ont_13129`, `ore_ont_12955`: outside exact classification fragment).
- Lean 4.36's `grind` emitted an ill-typed proof term in `Termination/Unraveling.lean` (worked around with an explicit case split; not yet reported upstream).
