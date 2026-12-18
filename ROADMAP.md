# Roadmap

SABRINA is a Lean 4 OWL 2 DL and DL-safe SWRL reasoner. Every module builds with zero `sorry` and only `propext`, `Classical.choice` and `Quot.sound` (`scripts/verify_axioms.py`). [ARCHITECTURE.md](ARCHITECTURE.md) describes the layers and the trust boundary; [CHANGELOG.md](CHANGELOG.md) records what has landed.

## Current state (v1.4.9)

- **Pipeline:** parallel EL++ completion (including compact simple-ABox separation), certified EL-Core ⊥-locality modular classification with positive-monotone object-property erasure (`ELCoreModular.lean`), certified log-checked global saturation coupled with a per-class tableau (`classifyCoupledOrSeed`), Horn-SHIQ, and exact per-class SROIQ(D) tableau on ⊥-modules as complete fallback. Classification, realization, and materialization use certified ABox abstraction with summary nodes and clash-guided lazy refinement (`ABoxAbstraction.lean`) on large ABoxes. DL-safe SWRL uses concrete grounding, data-value CEGAR with per-instance symbolic roll-up, and a proved bounded-successor fragment. Sessions combine incremental EL++ and OWL 2 RL + SWRL DRed lower bounds with a cached witness pool and model patching.
- **Official semantics (`realDatatypeMap` / `realBuiltinSem`):** end-to-end theorems cover **every** rule-free OWL 2 DL ontology and query unconditionally (`satisfiable_real_iff_all`, `entails_real_iff_all`, `RealAgree.universal`, `materializeOntologyRuntime_sound_all` — including `owl:real`, custom datatypes, `xsd:pattern`, `rdf:langRange`, `owl:topDataProperty`, `DatatypeDefinition`, `HasKey`, and anonymous individuals), and SWRL consistency, queries, and unrestricted `--classify` (`classifyWithRulesV_unrestricted_correct`) on real-free ontologies with real-safe rules (concrete grounding or data-value CEGAR).
- **Benchmarks (60 s, 16 workers):** **1,854 / 1,920 (96.56%)** on the full ORE 2015 classification corpus (**1,852** Lean-verified), and **1,868 / 1,937** including 17 modern OBO releases (Konclude 0.7.0: 1,904 / 1,920 ORE; head-to-head: both 1,862, only SABRINA 6, only Konclude 55, neither 14).
- **Gates:** `lake build`, `lake build SabrinaTests`, `verify_axioms.py`, `check_layers.py`, `check_trust.py`, W3C conformance 44/44 (full approved suite: 350/350, 0 wrong, 347 Lean-verified), and `regression_gate.py` (15 canaries).

## Open gaps in the guarantee

All rule-free OWL 2 DL decision gaps are closed. Missing proofs remain for SWRL rules outside the certified fragment (where the response sets `real_semantics_certified: false` or `lean_verified: false`) and for the completeness of `--materialize`:

1. **SWRL rules outside the certified fragment:** `owl:real` atoms or datatype definitions with rules, non-`dl-safe` profiles (`swrltab`, `bounded-successor`), unbound data variables, built-ins in heads, temporal built-ins, and unbounded value generation (e.g., non-functional `swrlb:add` chains).
2. **Completeness of `--materialize`:** every written axiom is proved entailed, but not that every entailed axiom of the written kinds is written. Proved so far: `coupledMatCore_sound_complete` (subclasses, unsatisfiable classes, types, same individuals, sub-object-properties; property assertions only for the candidates handed in) and `selectSubProperties_entails` (the direct filter loses nothing). Plan:
   1. **Specification `MaterializeComplete opts o out`:** for each written kind (`SubClassOf`, `ClassAssertion`, `SubObjectPropertyOf`, `SubDataPropertyOf`, `SameIndividual`, object and data property assertions) over the named signature, the asserted axioms plus the default output entail every entailed axiom; under `--all-inferred` the output contains it. Data values are counted up to value equality, since `"1"` and `"01"` as `xsd:integer`, or a value forced by a singleton facet range, are entailed without appearing as such in the ontology.
   2. **Coupled engine (done):** the candidates stay untrusted; `coupledMatChecked` adds check classes (per individual `b`, an edge to `b` along a non-candidate property; per data property, a value outside the well-formed candidates, normalized to `rdfs:Literal` when the candidate list is empty) to the same classification, reruns with all properties for the individuals a check names, and `coupledMatChecked_complete` / `coupledMaterializeWith_assertions_complete` prove the property assertions complete whenever the checks pass (`assertions_complete: true` in the response). The object check uses fresh super-properties of aligned power-of-two blocks of the properties (`roleAxioms`, a conservative extension: `entails_roleExt_iff`), so each individual's check is a union of a few `∃U.{b}`; any property the untrusted cover misses is added back (`outFor_cover`). CSP-guided `dataAnte` branching in `UnsatProof.lean` certifies data-check refutations even for non-empty candidate lists (`ore_ont_15030` now certifies on the first pass in 0.7 s with `assertions_complete: true`). The class, type, same-individual and sub-object-property completeness is lifted to the written output (`coupledMaterializeWith_complete`: asserted plus written axioms entail every entailed axiom of each requested category; the untrusted direct filters are checked by `rawComplete`, which writes any pair they would lose).
   3. **ABox abstraction (done) and runtime engine:** `materializeWithAbstractionRuntime_complete` proves end-to-end completeness under `realDatatypeMap` for all six materialized categories (computing summary extra upper bounds via `coupledMaterializeWith`, reusing `subMissingFrom`/`typeMissingFrom` coverage repairs, proving `no_sameInd_of_noEquality` via the `dupInd` bisimulation for equality-free ontologies, and falling back cleanly to `CoupledMaterialize` on overflow or uncertified summary checks). Runtime fallback (done for the core): `materializeOntologyRuntime_core_complete` (`Services/ABox/RuntimeComplete.lean`) proves sub-classes, types, sub-object-properties and same individuals complete. The class and type filters get the same `subMissingFrom`/`typeMissingFrom` repairs; sub-object-properties and same individuals are checked over every candidate the verified model or a checked module model cannot refute (`materializeSubProps_complete`, `materializeSameInds_complete`). Open: property assertions on this engine, which still reports `assertions_complete: false`.
   4. **Sub-data-property pass (done):** `materializeSubDataProps_complete` (`Services/ABox/SubDataComplete.lean`) proves end-to-end completeness of `materializeSubDataProps` under `realDatatypeMap`, covering `checkTiered`, certified-classification pruning (`coupledDataCleared`, `coupledDataPairs`), and model-based pruning (`groupDataWitness`, `groupDataRefuted`, `dataWitnessSupers`, `subDataRefuted`) via `restrictToSig` on ⊥-modules and disjoint-union models (`duInterp`, guarded by `disjointUnionSafe` and `TctxCovers` / `tctxCovers_build`).
   5. **CLI glue & top-level theorem (done):** `Services/ABox/MaterializeComplete.lean` defines the 7-category specification `MaterializeComplete opts o decls out`, proves completeness preservation for the fresh-axiom / SWRL guard-class filter (`filterFreshInferred_entails`), bounded-successor recheck (`boundedRecheck_preserves_entailed`), and direct/all sub-property selection (`selectSubProperties_preserves_*`, `filterAndSelectMaterialized_entails`), and proves the top-level theorem `materializeRuleFreePipeline_sound_complete` for the full rule-free `MATERIALIZED` pipeline: `MaterializeCoreComplete` (sub-classes, types, sub-object-properties, same individuals, sub-data-properties) on every consistent run, all three engines included, and the full `MaterializeComplete` whenever `assertionsComplete = true` (ABox-abstraction and coupled runs; the `materializeOntologyRuntime` fallback sets it to `false`). It holds on every rule-free ontology (`owl:real` and custom datatypes included: the ABox-abstraction proofs use `RealAgree.universal`), and covers the case where `materializeSubDataProps` declines: every candidate pair is then decided by a verified rule-free entailment check (`subDataFallback_spec`), and a pair without a verified verdict gives `UNSUPPORTED`.
   6. **DL-safe SWRL (done):** `--materialize` with DL-safe rules runs `materializeDLSafeSWRLPipeline` (`Services/ABox/SWRLMaterialize.lean`): the guarded lowering, the rule-free engines on it with the guard as auxiliary class, and only guard-free output. `materializeDLSafeSWRL_sound_complete` proves, under `realDatatypeMap` and `realBuiltinSem`: an exact consistency verdict; every written axiom entailed with the rules; with the rules, the written axioms entail every entailed sub-class, type, same-individual and sub-object-property axiom, and every sub-data-property axiom (`SWRLCoreComplete`); and when `assertions_complete` is true, every entailed property assertion is written (`SWRLAssertionsComplete`). The transfer lemmas (`lowering_model`, `lowered_entails_sound_ext`, `lowered_entails_complete`, `lowered_sat_iff`, and for property inclusions `lowered_entails_subObject_complete` / `lowered_entails_subData_complete` through the restricted model of `lowering_complete_model`) are in `Services/Rules/SWRLReduction/LoweringTransfer.lean`. The pipeline checks at runtime that concrete grounding is exact, that the guard is fresh and that the lowering keeps the signature; when a check fails, the earlier unproved route answers. For `SubDataPropertyOf(r s)` where a rule with data variables reads `r` (`concreteSourceProps`), the lowering can miss the inclusion, since it grounds those rules only at asserted values. Such pairs are decided on the ontology with the rules (`SWRL.subDataRuleCheck`, `subDataRuleBranch_sat_iff`): a fresh `t ⊑ r`, disjoint from `s`, with an anonymous witness, decided by the data-value CEGAR check. When that check does not decide a pair, the pipeline declines and the earlier route answers. Open: rules that copy the value of `r` into `s` in the head (`r(?x, ?v) ∧ swrlb:greaterThan(?v, 5) → s(?x, ?v)`); CEGAR instantiates them one value at a time and does not converge.

## Next steps

1. **Diagnose the 66 undecided ORE 2015 ontologies** before choosing techniques: for each, record the stage where it stalls (parse, normalize, saturation, coupled, tableau, exact), its expressivity (inverses, number restrictions, nominals, chains, datatypes, non-EL share), its failure mode (time or memory; one long test or many short ones), and Konclude's result. Group them, tag each group with the module codes below that address it, and build modules in order of how many ontologies each targets.
2. **Close the remaining 55 Konclude-only ORE 2015 ontologies:**
   - **Small `< 5 MB` stalls & blowups (15 ontologies):** debug single-class refutation budget failures in `UnsatProof.lean` (`ore_ont_4903`, `ore_ont_934`, `ore_ont_6134`) and GCI/cardinality blowups (`ore_ont_6298`, `ore_ont_12432`, `ore_ont_12451`, `ore_ont_3080`).
   - **3 small `UNSUPPORTED` ontologies** (`ore_ont_9600`, `ore_ont_13129`, `ore_ont_12955`): diagnose exact fragment rejections.
   - **Large Horn-SHIQ / FMA / giant ontologies (~37 ontologies):** reduce saturation memory & critical-node counts on 40–584 MB ontologies and extend `ELCoreModular` to union-defined / inverse-property families (`ore_ont_14817`, `ore_ont_9835`).
3. **Modern OBO timeouts (`pato`, `uberon-ext`, `go-plus`):** mitigate saturation `PathConsequences` blowup on thousands of role-absorbed chain-affected universals (`univ_aff`) and shared-model hub collisions (Konclude also times out on all three).
4. **Checkpointing:** persist the saturation graph and checked evidence so large sessions can re-verify and resume without re-saturating.
5. **General value-generating SWRL rules & binary data CSP constraints:** extend `DataCSP` with binary value constraints (`=`, `<`, `≤`, `x = y + c`) and generalize value-generation termination beyond the bounded-successor fragment.
6. **Compiled builds for Windows and macOS** (done: all four platforms build and pass the W3C gate in CI): `.github/workflows/build-binaries.yml` builds `sabrina-query`, `sabrina-session` and `sabrina-dev` on Linux x86_64, macOS arm64 (`macos-15`), macOS x86_64 (`macos-15-intel`) and Windows x86_64 (`windows-latest`), builds `SabrinaTests` and runs the W3C gate against the binaries on each; `release.yml` publishes all of them with one `checksums.txt`. All platforms link the small binaries (~30 MB instead of ~145 MB): `WorkspaceCLI/lean_init_shim.c` defines `lean_initialize` as the runtime-only initializer, a plain object that needs no linker-specific option (it replaced the GNU-only `--defsym` alias). Upstream, leanprover/lean4#5274 is still open, so a Lean upgrade alone would not fix the size. Remaining: run the regression gate per platform (it needs the benchmark corpus and POSIX timing), add a Linux arm64 build (`ubuntu-24.04-arm`), and decide whether CI on pull requests should build all platforms or only the release.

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
| `P-ABS2` | Binary absorption | Disjunctions from general axioms | Steigmiller, Glimm, Liebig |
| `P-ABSN` | Nominal absorption | Nominal merging (e.g. W3C `description-logic-501/502`) | Steigmiller, Glimm, Liebig |
| `H-CACHE` | Satisfiability/unsatisfiability caching across tests | Many similar tests | Konclude |
| `H-MERGE` | Model and pseudo-model merging | Many satisfiable tests | Konclude, FaCT++ |
| `H-VSIDS` | Activity-based branching and restarts | SAT-like hardness | CDCL / DPLL(T) for DLs (Sebastiani, Vescovi) |
| `C-KP` | Full known/possible-subsumer loop over every model found | Too many subsumption tests | Glimm, Horrocks, Motik, Shearer, Stoilos (2012) |
| `C-BND` | Lower/upper-bound TBox classification | Large ontologies with a small hard part | PAGOdA (Zhou et al.); MORe, Chainsaw |
| `K-HINT` | Hinted (LRAT-style) refutation certificates, small proofs | Checker cost as engines get faster | DRAT/LRAT, `cake_lpr`; Alrabbaa, Baader, Borgwardt, Koopmann, Kovtunova |
| `P-PARSE` | Parallel functional-syntax parser | Parse-bound ontologies (60–70% of wall time on the largest) | — |

References are to be checked against the literature before they are cited.

**Modularity candidates (`P-` modules).** SABRINA's modules are syntactic ⊥-locality modules (`Locality.lean`, `extractBotModule`) and the EL-core split (`ELCoreModular.lean`); no ⊤-locality exists yet. Assessment of the candidates:

| Code | Technique | Fit and caveats | Effort | Priority |
|---|---|---|---|---|
| `P-HCORE` | Horn-SHIQ core split: generalize `ELCoreModular` so the Horn part goes to `E-HORN` and only the non-Horn residual to `E-CPL` (MORe-style, Armas Romero et al.) | `E-HORN` already exists, verified. The EL split theorems (`validBotModule_of_el_split`, `elLocal_unsat_iff`) are EL-specific, so the proof is a generalization, not a swap of engines. Whether the ~37 large ORE ontologies are Horn-dominated is unknown until the diagnosis. | Medium | High, if the diagnosis confirms |
| `P-AD` | Atomic decomposition (Del Vescovo, Parsia, Sattler, Schneider) | Amortizes the repeated per-class ⊥-module extraction in the tableau fallback and exposes independent parts for parallel classification. The kernel only checks that each extracted module is ⊥-local, as today. Building the decomposition costs one module extraction per axiom, which may be too slow on the 40–584 MB ontologies; measure first. | Low–medium | Medium |
| `P-STAR` | ⊤⊥\*-locality (STAR) modules (Sattler, Schneider, Zakharyaschev) | Modules are no larger than ⊥-modules, but they preserve entailments only over the given signature: a module for `{A}` does not keep `A`'s superclasses outside the signature, which is why classifiers use ⊥-modules. Useful for single entailment queries (`--query`) and pairwise subsumption tests, not for per-class classification. The ⊤-locality soundness proof is the dual of the ⊥ one; the alternating fixpoint adds work. | Low–medium | Medium (queries) |
| `P-COND` | Conditioned / Datalog-based semantic locality (e.g. Armas Romero, Kaminski, Cuenca Grau, Horrocks) | Prunes axioms already settled by the EL core. Refutations and subsumptions found on a subset hold for the full ontology (monotonicity); models and non-subsumptions do not and must be checked against the full ontology. Since most answers in `pato`/`go-plus` are non-subsumptions, the gain there is unproven; the blow-up is in saturation (`PathConsequences`), not module size. | Medium | Low until profiled |
| `P-FORGET` | Uniform interpolation / forgetting (LETHE; Koopmann, Schmidt) | Interpolants can be much larger than the input or need fixpoint operators. Only the sound direction fits: derived interface axioms strengthen the lower bound of `C-BND`, each justified by an existing certificate. | High | Research |

**Benefits:** every answer records the modules that produced it (`engine`, heuristics used); toggling modules through `Strategy` presets yields the ablation table for the paper; diagnosis groups and fixes share the same codes; modules can be developed independently without touching the trusted core.

**Order:** (1) diagnosis of the 66 undecided ontologies; (2) scaffolding: interfaces, router, codes for existing modules, no behaviour change; (3) new modules in order of how many undecided ontologies each targets.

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

## Sub-property completeness: what is still missing

Proved today: for every rule-free ontology, sub-object-properties and sub-data-properties are complete on every consistent `--materialize` run (`materializeRuleFreePipeline_sound_complete`). For DL-safe rules, both are complete on every run the proved pipeline answers (`materializeDLSafeSWRL_sound_complete`). The gaps are the runs it does not answer, or answers only with an assumption:

1. **Rules that copy a value into the head.** For `SubDataPropertyOf(r s)` where a rule with data variables reads `r`, the pair is decided on the ontology with the rules (`subDataRuleCheck`). The data-value CEGAR check does not converge when a rule copies the value: with `owl:Thing ≡ {a}`, `DataPropertyRange(r xsd:integer[> 5])` and `r(?x, ?v) ∧ swrlb:greaterThan(?v, 5) → s(?x, ?v)`, the rules entail `r ⊑ s`, and CEGAR instantiates the rule at 6, 7, 8, … without end. Missing: a value-genericity lemma, saying that if a counterexample `r(x, v) ∧ ¬s(x, v)` exists, one exists with `v` among finitely many representatives fixed by the constants, facets and built-in comparisons of the ontology and the rules. Its basis exists for data ranges (`exists_vennPartition`, `samplePartition_*` in `DataRangeExact.lean`); it must be extended to the comparison built-ins. The check then tests one representative per region, a finite set of consistency checks.
2. **Undecided pairs fall back to an unproved route (visible, done).** Materialize responses now carry `core_complete`: `true` when a completeness theorem covers the run (every consistent rule-free run; with rules, every run of the proved pipeline), `false` otherwise, with `completeness_unproved` naming why the proved pipeline declined (`swrlPipelineDeclineReason`: lowering error, inexact concrete grounding, guard not fresh, signature not kept, or an undecided pair or engine step) or that the profile is not `dl-safe`. With rules on the fallback route, `assertions_complete` is now always `false`, since the engines' assertion proof is about the lowering, not the rules. Remaining: fewer such runs, by fixing items 1 and 3.
3. **Inexact concrete grounding.** The proved pipeline needs `concreteGroundingExact`; without it the earlier route answers, so neither sub-object nor sub-data completeness is proved. Missing: decide every pair the lowering does not settle directly on the ontology with the rules, as `subDataRuleCheck` does. For object properties the witness is a fresh role `t ⊑ r`, disjoint from `s`, with an anonymous `t`-edge; the role-extension lemmas exist (`extendObjProp`, `axiomHolds_extendObjProp_of_not_mentions`, `satisfiesDLSafeRule_extendObjProp_of_not_mentions`). This costs one CEGAR check per remaining pair, so the cost must be measured.
4. **Rules with anonymous individuals.** `subDataRuleCheck` requires rules without anonymous individuals (`ruleNoAnon`). Missing: a rule-level version of `axiomHolds_withAnonymous_agree` (rule satisfaction depends only on the anonymous individuals the rule names), so that the witness document only has to be fresh for the ontology and the rules.
5. **`owl:real` and non-real-safe built-ins.** The check runs only on real-free inputs with real-safe built-ins; elsewhere it declines. Missing: the same reduction through `decideRealOntology?` and the `RealAgree` bridge.
6. **Other rule profiles.** `swrltab` and `bounded-successor` never reach the proved pipeline, so nothing is proved for them. Missing: a lowering-transfer theorem for each profile (the analogue of `LoweringTransfer.lean`), or the per-pair check on the ontology with the rules, which does not depend on the lowering.

Related, outside sub-properties: the runtime fallback engine (`materializeOntologyRuntime`) still reports `assertions_complete: false`, so property assertions are not proved complete when it answers (gap 2.3 above).

## Known issues

- **Data-literal disjunctions in the tableau:** grounded DL-safe SWRL instances (`{a} ⊓ ∃p.D ⊓ q=v ⊑ C`) become disjunctions over data constraints at one node, which `E-TAB` explores branch by branch until its budget runs out, while the exact data solver answers in milliseconds (W3C gate `SWRL-001`: 19.6 s, of which two tableau runs take 6.4 s each). Candidate `H-DATA`: propagate data constraints before splitting, or route such problems to the exact solver first.
- 3 modern OBO classification timeouts at 60 s (`pato`, `uberon-ext`, `go-plus`; Konclude also times out).
- 4 `UNSUPPORTED` in the full ORE 2015 corpus (`ore_ont_10860`: SWRLTab class variables under `dl-safe`, Konclude also fails; `ore_ont_9600`, `ore_ont_13129`, `ore_ont_12955`: outside exact classification fragment).
- Lean 4.36's `grind` emitted an ill-typed proof term in `Termination/Unraveling.lean` (worked around with an explicit case split; not yet reported upstream).
