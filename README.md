<p align="center">
  <img src="images/logo-dark.webp" alt="SABRINA" width="680">
</p>

[![CI](https://github.com/TheHugoHypothesis/sabrina-reasoner/actions/workflows/ci.yml/badge.svg)](https://github.com/TheHugoHypothesis/sabrina-reasoner/actions/workflows/ci.yml)

**A kernel-verified SROIQ(D) OWL 2 DL and DL-Safe SWRL reasoner in Lean 4.**

SABRINA's decision procedure is proved sound and complete in Lean for the inputs it admits, under the OWL 2 Direct Semantics. There is no `sorry`, the only axioms are `propext`, `Classical.choice` and `Quot.sound` (checked over 283 headline theorems), the W3C OWL 2 DL conformance gate passes 44/44, and on the full approved W3C OWL 2 test suite (350 DL / Direct-Semantics runs) SABRINA passes all **350/350** with no wrong answers and 0 timeouts (347 `lean_verified`; [details](benchmarks/w3c-owl2-conformance/README.md)). The search engines are untrusted: an answer marked `lean_verified` is either computed by proved code or checked by a proved certificate checker, and `real_semantics_certified` says an end-to-end theorem states it under the official OWL 2 datatype map, `owl:real` included. [ROADMAP.md](ROADMAP.md) lists which services and inputs carry each guarantee.

## What it covers

- **OWL 2 DL and datatypes:** all 16 class constructors; TBox, RBox and ABox reasoning; regular role hierarchies; 33 XML Schema and OWL datatypes (Unicode 17.0.0 XSD 1.1 regular expressions, Exclusive XML Canonicalization); strict W3C §5.8.1-§5.8.2 and §11.2 validation (`--strict-owl2dl`).
- **DL-Safe SWRL:** rules in Functional-Style Syntax, Turtle and RDF/XML; roll-up and partial (CEGAR) grounding; multi-rule fixpoint chaining; `swrlb:*` built-ins.
- **Profiles:** `--dl-profile` (`owl2-dl`, `owl2-dl-strict`) and `--swrl-profile` (`dl-safe`, `bounded-successor`, `swrltab` for SWRLTab's `abox:hasClass` / `tbox:isSubClassOf` / `tbox:isOWLClass`) choose the semantics and are echoed in every response; SQWRL queries are ignored and counted.
- **Services:** classification (`--classify`), ABox realization, materialization of the inferred ontology (`--materialize` to `.ofn`, `.ttl` or `.owl`), minimal justifications (`--explain`), ⊥-locality module extraction and incremental sessions (`sabrina-session`).
- **Formats:** OWL 2 Functional-Style Syntax, RDF/XML 1.1 (streaming parser), Turtle 1.1 and OASIS XML import catalogs.

The formalization also characterizes which role hierarchies the compiler can rank, and reduces context-free grammar intersection emptiness to satisfiability under the literal pairwise reading of OWL 2 §11.1-§11.2.

## Build and verify

Use Lean 4.36.0 through the pinned [toolchain](lean-toolchain). The audit scripts need Python 3.

```sh
lake build
lake build SabrinaTests
python3 scripts/verify_axioms.py
python3 scripts/check_layers.py
python3 scripts/check_trust.py
python3 scripts/check_doc_names.py
python3 benchmarks/w3c-owl2-conformance/run_w3c_conformance.py
```

`lake build` checks [Verification.lean](Verification.lean) and builds `sabrina-query`, `sabrina-session` and `sabrina-dev`. `verify_axioms.py` lists the axioms behind every headline theorem, `check_layers.py` rejects upward imports, and `check_trust.py` fails if a correctness proof relies on anything an untrusted engine computes. `check_doc_names.py` checks that the code names and paths the documentation quotes still exist. CI runs all seven on every push to `main` and on every pull request. It also checks that the version in both lakefiles, `CITATION.cff` and the package README agree. The full W3C OWL 2 test suite (350 runs) runs nightly.

To release, run the **Prepare release** workflow from the Actions tab with the new version. It sets the version in those files (`scripts/bump_version.py`), turns CHANGELOG's `Unreleased` section into the new version's, commits and tags `vX.Y.Z` on `main`, and builds and publishes the release with binaries for Linux x86_64, macOS arm64 and x86_64, and Windows x86_64 (`.github/workflows/build-binaries.yml`, which also runs the W3C gate on each platform and can be run by hand before a release). Pushing a `v*` tag by hand also publishes a release; if the version files disagree with the tag, the workflow bumps them on `main` afterwards.

**Release builds.** The release binaries are built with `lake build -R -K release=true`: profile-guided optimization from [pgo/sabrina.profdata](pgo/sabrina.profdata), and ThinLTO with identical code folding on Linux and Windows. They classify about 12% faster than the default build and are about 8% larger. A ThinLTO link takes about 20 s per executable, so the default build skips both; `lake build -R` returns to it. Before a release, `python3 scripts/pgo_profile.py` rewrites the profile on Linux. It needs a system clang with `libclang_rt.profile.a` and `llvm-profdata` of the toolchain's LLVM version, and the benchmark corpus. It trains on ORE 2015 and OBO ontologies outside the regression gate, the W3C gate and the parser checks.

## Quick start

```sh
.lake/build/bin/sabrina-query --classify input.ofn --summary-only --workers 16
.lake/build/bin/sabrina-query --materialize input.ttl -o inferred.owl
.lake/build/bin/sabrina-query --explain input.owl --query "SubClassOf(:A :C)"
```

- `--workers` sets the thread count; answers never depend on it.
- `--strategy <preset>` (`default`, `horn-only`, `saturation-only`, `coupled-only`, `tableau-only`) and `--budget key=value,...` choose engines and tune search. They change speed, never answers.
- `--trace` prints stage events with timings as JSON lines on stderr.

`sabrina-dev` runs the same pipeline for diagnostics:

| Mode | Shows |
|---|---|
| `stages <file>` | stage timings of a classification |
| `saturation <file>` | the global saturation report |
| `critical <file>` | the named classes the saturation leaves to the search |
| `class <file> <IRI>` | the coupled search for one class at growing budgets |
| `certify <file>` | which closure checks reject the base saturation |
| `critabox <file>` | models for the individuals, why their grafts fail, and the per-class search on the grafted base |

[CLI_USAGE.md](CLI_USAGE.md) has the full flag reference.

## How it works

**Search however you like; trust only checkers.** The sources are layered, from bottom to top: `Observability`, `Semantics`/`Frontend`, `Calculi`, `Kernel`, `Engines`, `Procedures`, `Strategy`, `Services`, `CLI`. No module imports a higher layer, so the proved calculi and the Kernel's checkers cannot depend on the engines they check. [ARCHITECTURE.md](ARCHITECTURE.md) describes the layers and the trust boundary.

Classification tries, in order:

1. **Parallel EL++.** Pure EL++ ontologies go to a parallel, integer-interned completion classifier (SNOMED CT scale).
2. **Saturation coupled with tableau.** One global saturation settles most classes; the critical ones go to a parallel per-class tableau search that reuses the saturation (after Steigmiller and Glimm, JAIR 2015). The saturation is certified closed by `certifySatClosed`; a node answers a class directly only if it passes the root check `rootOkB`. Each satisfiable class is certified by a local model (`checkLocalModel`), and each unsatisfiable one by a refutation tree (`checkIntRefute`). Individuals that need search get one certified model grafted into the saturation first.
3. **Saturation alone, then Horn-SHIQ.** The certified saturation on its own, then consequence-based Horn-SHIQ saturation with a kernel-checked canonical model.
4. **Exact per-class SROIQ(D) tableau.** The complete fallback, using ⊥-locality modules and the proved tableau, for inputs outside the coupled fragment (such as `owl:real`, `HasKey`, or lowered SWRL rules).

Throughout:

- **Certificates, not trust.** No model or refutation closes a question until a proved Kernel checker accepts it. Parallelism and budgets change scheduling, never soundness.
- **No early give-up.** When a budget runs out the strategy escalates or switches engine; it never turns a slow case into `UNSUPPORTED`.
- **Locality.** A hash-indexed ⊥-module index confines each search to the module of its signature.
- **Role axioms.** Chains, inverses, symmetry and transitivity are compiled to automata and closed incrementally, with a proof that closure preserves earlier facts.
- **Proof-neutral tracing.** Trace hooks are the identity (`rfl`), and the traced classifier is proved equal to the verified one.

## Evaluation

On the full **1,937-ontology** classification benchmark (all **1,920 ORE 2015** ontologies plus **17 modern OBO releases** such as `chebi-lite`, `go-basic`, `mondo-base`, and `uberon-base`; 16 workers, 60 s timeout), SABRINA decides **1,868 / 1,937** (**1,854 / 1,920 ORE 2015 = 96.56%**), of which **1,866** are Lean-verified (with 0 consistency disagreements against Konclude 0.7.0 and HermiT 1.4.5). [ROADMAP.md](ROADMAP.md) lists the remaining timeouts and next steps.

The [counterexamples](counterexamples/) are standalone OWL ontologies. T1 is an inconsistent nine-axiom ontology that OWL API accepts as OWL 2 DL; HermiT 1.4.5.519 and Openllet 2.6.5 report it as consistent. K1 is a minimal extract from `ore_ont_6333` where Konclude v0.7.0 misses `Ketone ⊑ AcylCompound`, which SABRINA proves in Lean's kernel.

The cross-reasoner boundary audit runs after building SABRINA and needs Java 17 or later and Maven:

```sh
python3 benchmarks/sabrina-vs-reasoners/run_boundary_audit.py --out /tmp/boundary_audit.json
```

The [benchmark guide](benchmarks/sabrina-vs-reasoners/README.md) explains how to reproduce the cross-reasoner audit, ORE 2015 comparisons, and synthetic scaling suites.

## Citation and license

Cite the archived release [10.5281/zenodo.24521179](https://doi.org/10.5281/zenodo.24521179). [CITATION.cff](CITATION.cff) has the citation metadata, and [LICENSE](LICENSE) the MIT license.
