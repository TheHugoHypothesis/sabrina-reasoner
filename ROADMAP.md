# Roadmap

What SABRINA still needs. [CHANGELOG.md](CHANGELOG.md) records what is done, and [ARCHITECTURE.md](ARCHITECTURE.md) describes how it works.

In order of importance:

1. **Speed and memory:** 41 of the 1,936 benchmark ontologies are not decided in 60 s.
2. **Gaps in the guarantee:** some answers about rules carry no proof, and the parsers are trusted.
3. **Architecture:** which engine runs, when and with what limits is still partly fixed by hand.

## 1. Ontologies that are not decided

39 run out of time or memory, and 2 are refused (see "Known limits"). Konclude solves 27 of the 39. The groups come from a rerun of the ontologies that the last full benchmark left open, with 60 s, 5 workers and 7 GB each. A full benchmark of this version is still to be done. `ore_ont_7557` and `ore_ont_9577` finish so close to the limit that they do not always make it.

| Where the time goes | Count | Konclude solves | Ontologies (`ore_ont_` left out) |
|---|---|---|---|
| Search class by class | 14 | 11 | `uberon-ext`, `pato`, 5162, 13229, 9791, 14817, 6627, 9663, 13242, 7914, 15074, 1028, 4669, 3794 |
| Saturation, too slow or out of memory | 11 | 6 | 7646, 7192, 10926, `go-plus`, 1194, 16286, 1270, 15687, 3215, 10949, 20 |
| ABox model, when individuals need search | 8 | 4 | 2574, 10568, 15846, 10838, 5548, 1066, 11196, 11553 |
| Shared models | 3 | 3 | 15695, 9835, 11695 |
| Tableau, after the coupled classifier gave up | 2 | 2 | 2738, 2874 |
| Lazy rule loop | 1 | 1 | 12451 |

What each group needs:

- **Search class by class.** Thousands of classes each need a search, or a few need a very long one, and turns only share out that time. What would help is fewer searches (more superclasses ruled out by each model, clashes remembered between classes) and saturation that leaves fewer classes open.
- **Saturation.** Memory first: `ore_ont_1270` and `ore_ont_16286` need more than 20 GB where Konclude takes under 2 s, so something grows that should not. Then the check of the saturation log on the largest files.
- **ABox model.** The model of all individuals is built, joined to the saturation and certified as one piece, and again after each change. It should be split into parts that are checked once.
- **Shared models.** Building them costs more than it saves here. They need a budget, or a turn like the other engines.
- **Tableau.** Find out why the coupled classifier leaves these two open. The tableau is far too slow for thousands of classes.
- **Lazy rule loop.** Classification finishes, and the search for models that break a rule does not. See "Rules on the coupled engine" below.

A change that only helps one ontology is not worth its complexity. Prefer one that moves a group, and add a family to `benchmarks/growth/` for every cost that turns out to grow too fast.

## 2. Gaps in the guarantee

Every answer about an OWL 2 DL ontology without rules is covered by the theorems. What is not:

| Gap | What happens today | What is needed |
|---|---|---|
| Rules that read data values nobody asserted, next to `owl:real` or `owl:topDataProperty` | `UNKNOWN`, or an answer with `lean_verified: false` | A theorem that relates the data values of the two datatype maps, not only the axioms they satisfy |
| Rules that keep generating values, such as `p(x, v) → p(x, v + 1)` | The search stops and the answer is `UNKNOWN` | Undecidable in general. Wider decidable fragments than the bounded successor |
| Products, dates and string functions of unknown values | Left undecided beyond linear arithmetic and the order of numbers and strings | More theories in `DataTheory.lean` |
| The rule profiles `swrltab` and `bounded-successor` | Sound, but `core_complete: false` in `--materialize` | Run `swrltab` through the proved pipeline, and prove the axiom kinds that `boundedTransfers` leaves out |
| `--explain` over a datatype that lost its definition | `UNSUPPORTED` when values must be counted, or beyond six such datatypes | A decision procedure for data constraints over undefined datatypes |
| `--materialize` when a check stays undecided | `assertions_complete: false` or `core_complete: false` | Follows from the gaps above |
| The parsers and the RDF mapping | Tested, not proved | See "Parser assurance" |
| Running time | Measured by the growth tests, not proved | Bounds for the Kernel checkers first: they are small and run on every answer |

## 3. Architecture

Open questions, to settle before more engines are added:

- **One scheduler.** Only the engines inside the coupled classifier take turns with growing budgets. The Horn engine, ABox abstraction, the EL core and the complete tableau still run in a fixed order behind size limits. Should they take turns too? The complete tableau has no budget, so it would need one, with a proof that some budget is always enough.
- **Limits that end a search.** The last turn, the number of alternative ABox models, the 32 rounds of the lazy rule loop, the 6 rounds of ABox abstraction and the 20,000 concepts of the hypertableau. Each should become a budget that grows, or a test of whether the technique pays off.
- **One unit of cost.** The refutation search and the hypertableau count work, the model search counts calls. Turns are only fair with one unit.
- **EL core for full output.** It runs only with `--summary-only`, because it returns counted arrays. The method would serve full classification as well.
- **Rules on the coupled engine.** The lazy rule loop classifies with the coupled engine but looks for its models with the tableau, which is far slower.
- **Completeness from the answer.** Classification is checked class by class, whatever engine answered. The completeness of `--materialize` still rests on one proof for each engine. If the Kernel checked that every candidate is entailed or refuted, a new engine would need no proof.
- **Resuming work.** Keep the saturation and its checked evidence, so that a session or a second query does not start again.
- **Size of the code.** Four engines search for models with separate code. Which of them still earns its place should be measured by switching each one off over the corpus.

## 4. Techniques to borrow

Not used yet, or only in part. Each is an untrusted search or a rewrite that the Kernel can check, so none of them puts an answer at risk.

| Technique | Would help with | What it needs here | Source |
|---|---|---|---|
| **Splitting the ABox into work packages** with a shared cache of the partial models | Large critical ABoxes, in time and memory | The base model is built as one graph today. The Kernel would check the parts and how they meet | [Steigmiller and Glimm, ESWC 2021](https://link.springer.com/chapter/10.1007/978-3-030-77385-4_2) |
| **Caching unsatisfiable label sets** across classes, and pool-based merging for cardinalities | Classes that repeat the same clash, and number restrictions | Refutations are already shared between a class and its superclasses. Next are the labels of single nodes | [Steigmiller, Liebig and Glimm, IJCAR 2012](https://link.springer.com/content/pdf/10.1007%2F978-3-642-31365-3_40.pdf) |
| **Consequence-based reasoning for SROIQ** | Ontologies where saturation leaves many classes open: it derives disjunctions instead of guessing | A new checker for its derivations. The largest item here | [Tena Cucala, Cuenca Grau and Horrocks, IJCAI 2018](https://www.ijcai.org/proceedings/2018/0272.pdf), [2021](https://www.cs.ox.ac.uk/people/ian.horrocks/Publications/download/2021/CucalaGH21.pdf) |
| **Splitting off the Horn part**, as the EL core does for EL | Large ontologies with a small part that is not Horn | The split theorems are written for EL and must be generalized | [Armas Romero, Cuenca Grau and Horrocks, ISWC 2012](https://link.springer.com/content/pdf/10.1007/978-3-642-35176-1_1.pdf) |
| **Atomic decomposition** | Repeated module extraction in the tableau, and tests between classes that share no module | Only the locality check that exists. Measure its cost on the largest ontologies first | [Del Vescovo et al., JAIR 2020](https://jair.org/index.php/jair/article/download/12151/26626), [Zhao et al., WOMoCoE 2020](https://ceur-ws.org/Vol-2708/womocoe2.pdf) |
| **Smaller modules through Datalog** | Single queries, where a ⊥-module keeps too much | A proof that the module keeps the kind of entailment asked for | [Armas Romero et al., JAIR 2016](https://jair.org/index.php/jair/article/view/10987) |
| **Linear programming for cardinalities and nominals** | Large numbers and nominals, where merging tries combinations | The solver's answer as a certificate: a solution, or a combination of inequalities that is impossible | [Faddoul, Haarslev and Möller, 2009](https://www.ifis.uni-luebeck.de/~moeller/papers/2009/FHM09.pdf), [Farid and Haarslev, 2018](https://arxiv.org/pdf/1810.00916) |
| **Clause learning from SAT solvers** | Many disjunctions in one class | Learned clauses that become steps of the refutation. Backjumping exists, learning only as whole label sets | [Vescovi, PhD thesis, Trento](https://iris.unitn.it/retrieve/0f0483fc-31e6-43ea-9561-0143df25b565/thesis_mv.pdf) |
| **Trimmed and streamed certificates** | The time and memory of the Kernel checks | Drop the steps that no conclusion uses, and check while the search still runs | [Lammich, IJCAR 2024](https://link.springer.com/chapter/10.1007/978-3-031-63498-7_26) |
| **Abstract ABoxes that refine upwards** | Materialization of large, regular ABoxes | Today's summary bounds the facts from above. This one bounds them from below, and both together leave less to test | [Glimm, Kazakov and Tran, 2017](https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui.inst.090/Publikationen/2017/GlKT17a.pdf) |
| **Known and possible subsumers for properties** | Slow property hierarchies in `--materialize` | Used for classes only. The paper reduces properties to classes | [Glimm et al., JWS 2012](https://www.cs.ox.ac.uk/boris.motik/pubs/ghms12ontology-classification.pdf) |

Considered and set aside: an EL engine on the GPU, because saturation is only a few percent of the time on the slowest EL ontologies; and forgetting, because its results can be much larger than the input.

## 5. Parsers and platforms

### Parser assurance

A parser that misreads a document changes the question, and no proof would notice.

- Prove that the functional-syntax reader inverts the printer. This needs the reader without `partial def`.
- Then a grammar for the accepted subset, with the reader proved sound against it. The RDF mapping stays tested: its specification is a table of triple patterns.
- Optional: fuzzing guided by coverage.

### Speed and platforms

- Numbers instead of IRI strings from the parser onwards. Every engine still hashes strings when it starts.
- Turtle documents are read on one thread. Functional syntax and RDF/XML are not.
- Linux arm64 binaries, and the regression gate on every platform.

## 6. Known limits

- `owl:imports` that cannot be resolved end the run. There is no option to go on without them.
- Documents whose entities or prefixes expand to more than ten times their size and 10 MB are refused, in case they are an attack (`iriExpansionBudget`).
- `--materialize --format rdfxml` refuses properties without an XML name and characters XML forbids. Turtle and functional syntax have no such limit.
- `ore_ont_10860` uses class variables of SWRLTab and `ore_ont_9600` is outside the exact fragment. Both answer `UNSUPPORTED`.
- Rule instances over data values become disjunctions that the tableau tries one by one, although the data solver decides them at once.
- The `sio` canary is skipped, because its file is not in the corpus.
