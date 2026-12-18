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
   6. **DL-safe SWRL (done except one sub-data-property case):** `--materialize` with DL-safe rules runs `materializeDLSafeSWRLPipeline` (`Services/ABox/SWRLMaterialize.lean`): the guarded lowering, the rule-free engines on it with the guard as auxiliary class, and only guard-free output. `materializeDLSafeSWRL_sound_complete` proves, under `realDatatypeMap` and `realBuiltinSem`: an exact consistency verdict; every written axiom entailed with the rules; with the rules, the written axioms entail every entailed sub-class, type, same-individual and sub-object-property axiom, and every sub-data-property axiom whose sub-property no rule with data variables reads from (`SWRLCoreComplete`); and when `assertions_complete` is true, every entailed property assertion is written (`SWRLAssertionsComplete`). The transfer lemmas (`lowering_model`, `lowered_entails_sound_ext`, `lowered_entails_complete`, `lowered_sat_iff`, and for property inclusions `lowered_entails_subObject_complete` / `lowered_entails_subData_complete` through the restricted model of `lowering_complete_model`) are in `Services/Rules/SWRLReduction/LoweringTransfer.lean`. The pipeline checks at runtime that concrete grounding is exact, that the guard is fresh and that the lowering keeps the signature; when a check fails, the earlier unproved route answers. Open: `SubDataPropertyOf(r s)` where `r` is in `concreteSourceProps` (read by a rule with data variables). The lowering grounds those rules only at asserted values, so it can miss such an inclusion: with `owl:Thing ≡ {a}`, `DataPropertyRange(r xsd:integer[> 5])` and the rule `r(?x, ?v) ∧ swrlb:greaterThan(?v, 5) → s(?x, ?v)`, the rules entail `r ⊑ s`, but the lowering does not. A fix needs a per-pair check on the ontology with a fresh sub-property `t ⊑ r` disjoint from `s`, lowered again. In ORE 2015, `ore_ont_13129` (`Age`) and `ore_ont_714` (`track_count`, `track_number`) have the pattern; neither is answered by the proved route today (13129 is `UNSUPPORTED` for another reason, 714 takes another route).

## Next steps

1. **Diagnose the 66 undecided ORE 2015 ontologies** before choosing techniques: for each, record the stage where it stalls (parse, normalize, saturation, coupled, tableau, exact), its expressivity (inverses, number restrictions, nominals, chains, datatypes, non-EL share), its failure mode (time or memory; one long test or many short ones), and Konclude's result. Group them, tag each group with the module codes below that address it, and build modules in order of how many ontologies each targets.
2. **Close the remaining 55 Konclude-only ORE 2015 ontologies:**
   - **Small `< 5 MB` stalls & blowups (15 ontologies):** debug single-class refutation budget failures in `UnsatProof.lean` (`ore_ont_4903`, `ore_ont_934`, `ore_ont_6134`) and GCI/cardinality blowups (`ore_ont_6298`, `ore_ont_12432`, `ore_ont_12451`, `ore_ont_3080`).
   - **3 small `UNSUPPORTED` ontologies** (`ore_ont_9600`, `ore_ont_13129`, `ore_ont_12955`): diagnose exact fragment rejections.
   - **Large Horn-SHIQ / FMA / giant ontologies (~37 ontologies):** reduce saturation memory & critical-node counts on 40–584 MB ontologies and extend `ELCoreModular` to union-defined / inverse-property families (`ore_ont_14817`, `ore_ont_9835`).
3. **Modern OBO timeouts (`pato`, `uberon-ext`, `go-plus`):** mitigate saturation `PathConsequences` blowup on thousands of role-absorbed chain-affected universals (`univ_aff`) and shared-model hub collisions (Konclude also times out on all three).
4. **Checkpointing:** persist the saturation graph and checked evidence so large sessions can re-verify and resume without re-saturating.
5. **General value-generating SWRL rules & binary data CSP constraints:** extend `DataCSP` with binary value constraints (`=`, `<`, `≤`, `x = y + c`) and generalize value-generation termination beyond the bounded-successor fragment.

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

## Known issues

- **Data-literal disjunctions in the tableau:** grounded DL-safe SWRL instances (`{a} ⊓ ∃p.D ⊓ q=v ⊑ C`) become disjunctions over data constraints at one node, which `E-TAB` explores branch by branch until its budget runs out, while the exact data solver answers in milliseconds (W3C gate `SWRL-001`: 19.6 s, of which two tableau runs take 6.4 s each). Candidate `H-DATA`: propagate data constraints before splitting, or route such problems to the exact solver first.
- 3 modern OBO classification timeouts at 60 s (`pato`, `uberon-ext`, `go-plus`; Konclude also times out).
- 4 `UNSUPPORTED` in the full ORE 2015 corpus (`ore_ont_10860`: SWRLTab class variables under `dl-safe`, Konclude also fails; `ore_ont_9600`, `ore_ont_13129`, `ore_ont_12955`: outside exact classification fragment).
- Lean 4.36's `grind` emitted an ill-typed proof term in `Termination/Unraveling.lean` (worked around with an explicit case split; not yet reported upstream).
