# Roadmap

What SABRINA still needs. [CHANGELOG.md](CHANGELOG.md) records what is done, and [ARCHITECTURE.md](ARCHITECTURE.md) describes how it works.

In order of importance:

1. **Undecided ontologies:** 30 of the 1,936 benchmark ontologies and 118 of 5,000 others get no answer in 60 s. Konclude solves 82 of these 148.
2. **Gaps in the guarantee:** the RDF/XML and Turtle readers are trusted, and some answers about rules carry no proof.
3. **Open architecture:** which engine runs, when and with what limits is still partly fixed by hand. The user should be able to choose, with the same guarantee for every choice.

## 1. Ontologies that are not decided

### Benchmark (ORE 2015 and modern OBO releases)

29 run out of time, and `ore_ont_10860` is refused (see "Known limits").

| Where the time goes | Count | Konclude solves | Ontologies (`ore_ont_` left out) |
|---|---|---|---|
| Search class by class | 13 | 10 | `uberon-ext`, `pato`, 5162, 13229, 9791, 14817, 6627, 9663, 13242, 7914, 1028, 4669, 3794 |
| Model of the individuals, when they need search | 6 | 2 | 2574, 10838, 5548, 1066, 11196, 11553 |
| Saturation of very large ontologies | 5 | 2 | 7646, 7192, `go-plus`, 1194, 3215 |
| Shared models | 3 | 3 | 15695, 9835, 11695 |
| Lazy rule loop | 1 | 1 | 12451 |
| Strings that must fit several patterns | 1 | 1 | 9600 |

The stages were measured with v1.4.13. Measure a group again before working on it.

- **Search class by class.** Thousands of classes each need a search, or a few need a very long one. What would help is fewer searches (more superclasses ruled out by each model, clashes remembered between classes) and saturation that leaves fewer classes open.
- **Model of the individuals.** It is built, joined to the saturation and certified as one piece, and again after each change. It should be split into parts that are checked once.
- **Saturation.** The check of the saturation log and of the graph on the largest files.
- **Shared models.** Building them costs more than it saves here. They need a budget, or a turn like the other engines.
- **Lazy rule loop.** Classification finishes, and the search for models that break a rule does not. It should look for them with the coupled engine instead of the tableau.
- **Strings that must fit several patterns.** See the table below.

### Outside the benchmark

Ontologies with nominals are the weakest spot: 7% of them stay open, and 2 to 5% of those with any other OWL feature. Of the 107 ontologies with SWRL rules, 34 stay open.

| Cause | Examples | What is needed |
|---|---|---|
| Long enumerations: `ObjectOneOf` becomes a right-nested disjunction, one label for every tail of the list | iso, odeClasses | A balanced tree of disjunctions. Splitting the list into assertions is not enough: the shared models need the partial disjunctions |
| Strings that must fit several `xsd:pattern` facets | gfvo, `ore_ont_9600` | A search over tables of numbered automaton states. A proved prototype is on the branch `string-tables` |
| The check of nominals rejects the models that are found | figure9, figure10 | Compare `certNominals` with the specification: it may ask for more than it needs |
| One `HasKey` axiom keeps an ontology away from the coupled classifier | lpdeskOnto | Keys in the coupled classifier. They concern named individuals only |
| SWRL rules, mostly in ontologies that also have nominals | ecto, fypo, pcl | Not measured yet. First find out whether the ontology without its rules or the check of the rules takes the time |

Half of these 5,000 ontologies are kept aside: only their totals are looked at, so that they still show whether SABRINA is tuned to what it was tested on.

### Speed

On the 6,616 ontologies that both decide, SABRINA takes 2,174 s and Konclude 1,941 s. On the benchmark SABRINA is slightly ahead, on the others behind (758 s against 486 s). Small and middle-sized ontologies outside the benchmark are where to look first.

A change that only helps one ontology is not worth its complexity. Prefer one that moves a group, compare all answers with the version before, and add a family to `benchmarks/growth/` for every cost that turns out to grow too fast.

## 2. Gaps in the guarantee

An answer with `lean_verified: true` is proved for the ontology as SABRINA read it. What is missing:

| Gap | What happens today | What is needed |
|---|---|---|
| RDF/XML, Turtle, the mapping from RDF to OWL, the choice of the format, and imports | Tested, not proved | The same as for `.ofn`: an independent definition, a total reference reader, and a proof that the fast reader agrees with it |
| `lean_verified` and the text of the file | The label speaks about the parsed document, also for `.ofn`, where reading is proved | A `Claim` about the text, with `FunctionalSyntaxFast.parseDocumentWithId_sound` |
| "Always answers", from the W3C definition of OWL 2 DL | Proved under three assumptions: no `DisjointUnion` of `owl:Thing` or `owl:Nothing` (`NoBuiltinDisjointUnion`), no datatype defined twice (`NoDuplicateDatatypeDef`), and only patterns that SABRINA can read (`PatternsReadable`) | The program handles the first two, so only the proof is missing. For the third, `applicableFacet` must check the pattern |
| `--dl-profile owl2-dl-strict` differs from the W3C text | It refuses valid ontologies (some trees of anonymous individuals, `HasKey` with an inverse, an assertion between anonymous individuals written twice, `DisjointUnion` of `owl:Thing`) and accepts some invalid ones (`owl:topDataProperty` in class expressions, some cycles through `owl:topObjectProperty`) | Make the check equal to `SpecDL.OWL2DLRegular`, and prove both directions |
| Rules that read data values nobody asserted, next to `owl:real` or `owl:topDataProperty` | `UNKNOWN`, or an answer with `lean_verified: false` | A theorem that relates the data values of the two datatype maps, not only the axioms they satisfy |
| Rules that keep generating values, such as `p(x, v) → p(x, v + 1)` | The search stops and the answer is `UNKNOWN` | Undecidable in general. Wider decidable fragments than the bounded successor |
| Products, dates and string functions of unknown values | Left undecided beyond linear arithmetic and the order of numbers and strings | More theories in `DataTheory.lean` |
| The rule profiles `swrltab` and `bounded-successor` | Sound, but `core_complete: false` in `--materialize` | Run `swrltab` through the proved pipeline, and prove the axiom kinds that `boundedTransfers` leaves out |
| `--explain` over a datatype that lost its definition | `UNSUPPORTED` when values must be counted, or beyond six such datatypes | A decision procedure for data constraints over undefined datatypes |
| `--explain` over a restriction OWL 2 does not allow | The list shows SABRINA's own name for it (`urn:sabrina:unknown-restriction:…`) | Print the axiom as it stands in the document |
| `--materialize` when a check stays undecided | `assertions_complete: false` or `core_complete: false` | Follows from the gaps above |
| Running time | Measured by the growth tests, not proved | Bounds for the Kernel checkers first: they are small and run on every answer |

The RDF mapping has no grammar to prove against: its W3C specification is a table of triple patterns, which has to be written down as a relation first.

## 3. Open architecture

The user chooses the engines and the schedule, and every choice keeps the same guarantee. No engine is removed for this, and the order of today becomes the default.

### Design

- **One list of open questions.** It starts with everything the answer needs: whether the ontology is consistent, which classes can have members, and which class is below which. Realization and materialization add the types and facts of individuals.
- **Engines for the whole ontology run first, once each:** parallel EL, saturation, Horn, the EL core and ABox abstraction. Each settles many questions together.
- **Search engines take turns on what is left:** model search, refutation search and the hypertableau, with budgets that grow.
- **The proved tableau runs last,** without a budget, on what is still open.
- **The Kernel checks the evidence of untrusted engines** before a question is crossed off. Engines proved in Lean are covered by their own theorems.
- **The engines share their state:** saturation, models, clashes and caches. Entries that were not checked only guide the search.

| Setup | Engines | Schedule | Proved tableau at the end | Guarantee |
|---|---|---|---|---|
| Default | All that fit | Engines for the whole ontology once, then turns | Yes | Sound and complete |
| One engine | For example only the hypertableau | Its own budget keeps growing | Yes | Sound and complete |
| Fixed order | Any list | Each runs to its limit, then the next | Yes | Sound and complete |
| Strict | Any list, and nothing else | Any of these | No | Sound, but it may answer `UNKNOWN` |

### Steps

Each step must give the answers of today with no real slowdown.

1. **An interface for the search engines.** An engine takes a question, a budget and the shared state, and returns a model, a refutation or "not finished". `takeTurns` then runs over a list of engines. First use: a run with only the hypertableau.
2. **One unit of work.** The refutation search and the hypertableau count work, the model search counts calls and labels. Turns are only fair with one unit.
3. **The pipeline as data.** Replace the engine switches of the `Strategy` record and the fixed order in `Strategy/Pipeline/Runtime.lean` by a list of engines and a schedule, given on the command line or in a file. The answer names the engine that settled each part.
4. **One theorem for every setup.** Crossed-off questions are correct, and an empty list means the answer is complete. The completeness of `--materialize` still rests on one proof for each engine. The evidence must settle questions in bulk, because checking every pair of classes alone is far too slow.
5. **The engines for the whole ontology behind the same interface.** This also lets the EL core serve full output. Today it runs only with `--summary-only`.
6. **Compare setups.** One command that runs two setups over the same ontologies and reports what is gained, lost and slower. It also shows which of the four search engines still earn their place.

### Open questions

- **Limits that end or prevent a search:** the last turn, the size from which shared models are not stacked on the model of the individuals (`stackSharedModel?`), the 32 rounds of the lazy rule loop, and the 6 rounds and the least number of individuals of ABox abstraction. Each should become a budget that grows, or a test of whether the technique pays off.
- **A budget for the proved tableau,** so that it can take turns too. This needs a proof that some budget is always enough.
- **Resuming work.** Keep the saturation and its checked evidence, so that a session or a second query does not start again.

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

Not planned: an EL engine on the GPU, because saturation is only a few percent of the time on the slowest EL ontologies, and forgetting, because its results can be much larger than the input.

## 5. Platforms and tools

- Numbers instead of IRI strings from the parser onwards. Every engine still hashes strings when it starts.
- Turtle documents are read on one thread. Functional syntax and RDF/XML are not.
- Linux arm64 binaries, and the regression gate on every platform.
- Fuzzing of the RDF/XML and Turtle readers guided by coverage, as long as they are not proved.
- The `sio` canary of the regression gate is skipped, because its file is not in the corpus.

## 6. Known limits

- `owl:imports` that cannot be resolved end the run. There is no option to go on without them.
- Documents whose entities or prefixes expand to more than ten times their size and 10 MB are refused, in case they are an attack (`iriExpansionBudget`).
- Data ranges over several data properties at once (`DataSomeValuesFrom` with more than one property) cannot be read. OWL 2 DL defines no datatype that would need them.
- `--materialize --format rdfxml` refuses properties without an XML name and characters XML forbids. Turtle and functional syntax have no such limit.
- `ore_ont_10860` uses class variables of SWRLTab and is `UNSUPPORTED`.
- Rule instances over data values become disjunctions that the tableau tries one by one, although the data solver decides them at once.
