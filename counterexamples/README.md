# Role-Hierarchy Boundary Counterexamples (`T1`–`T5`)

Standalone OWL 2 Functional-Style Syntax (`.ofn`) ontologies accompanying the paper's Proposition on literal W3C §11.1–§11.2 undecidability and the cross-reasoner empirical audit. Every ontology in this directory is mathematically **UNSATISFIABLE** under W3C OWL 2 Direct Semantics.

| File | Valid W3C OWL 2 DL? | Passes Literal §11.1–§11.2? | Ground Truth | OWL API 5.1.20 | JFact 5.0.3 | HermiT 1.4.5.519 | Openllet 2.6.5 | Konclude v0.7.0-1138 | SABRINA `owl2-dl` (default) | SABRINA `owl2-dl-strict` |
|---|:---:|:---:|:---:|---|---|---|---|---|---|---|
| `T1_acyclic_valid_owl2dl.ofn` | **Yes** | **Yes** | **UNSAT** | `inProfile=true` | **UNSAT** | **CONSISTENT (bug)** | **CONSISTENT (bug)** | **UNSAT** | **UNSAT** (certified) | **UNSAT** (certified) |
| `T1b_acyclic_2way_inverse.ofn` | **Yes** | **Yes** | **UNSAT** | `inProfile=true` | **UNSAT** | **UNSAT** | **CONSISTENT (bug)** | **UNSAT** | **UNSAT** (certified) | **UNSAT** (certified) |
| `T2_fwd_mixed_cycle.ofn` | No (mixed cycle) | **Yes** | **UNSAT** | Rejects | Throws (cycle) | Throws (not reg.) | Warns/drops -> **CONS.** | **CONSISTENT (silent)** | **UNSAT** (certified) | Rejects (not regular) |
| `T3b_inv_2way_mixed_cycle.ofn` | No (mixed cycle) | **Yes** | **UNSAT** | Rejects | Throws (cycle) | Throws (not reg.) | Warns/drops -> **CONS.** | **CONSISTENT (silent)** | **UNSAT** (certified) | Rejects (not regular) |
| `T3_inv_1way_mixed_cycle.ofn` | No (mixed cycle) | **Yes** | **UNSAT** | Rejects | Throws (cycle) | **CONSISTENT (silent)** | Warns/drops -> **CONS.** | **CONSISTENT (silent)** | **UNSAT** (certified) | Rejects (not regular) |
| `T4_prop1_cfg_intersection.ofn` | No (mixed cycle) | **Yes** | **UNSAT** | Rejects | Throws (cycle) | **CONSISTENT (silent)** | Warns/drops -> **CONS.** | **CONSISTENT (silent)** | **UNSAT** (certified) | Rejects (not regular) |
| `T5_fwd_cfg_intersection.ofn` | No (mixed cycle) | **Yes** | **UNSAT** | Rejects | Throws (cycle) | Throws (not reg.) | Warns/drops -> **CONS.** | **CONSISTENT (silent)** | **UNSAT** (certified) | Rejects (not regular) |

How to read the table:

- **T1 and T1b are valid OWL 2 DL**, so every OWL 2 DL reasoner must report them inconsistent. HermiT on T1 and Openllet on T1/T1b answer CONSISTENT: these are completeness bugs. T1's refutation: `p(a,b), q(b,c)` give `h(c,a)` by the chain `q⁻∘p⁻ ⊑ h`; `h⁻ ⊑ m` gives `m(a,c)`; with `r(c,d)` the chain `r⁻∘m⁻ ⊑ l` gives `l(d,a)`; `l⁻ ⊑ n` gives `n(a,d)`; `a ∈ ∀n.mark` then forces `d ∈ mark`, against `d ∈ ¬mark`. The order `p, q < h < m < l < n`, `r < l` makes the hierarchy regular.
- **T2–T5 are outside OWL 2 DL** under the textbook regularity condition (the one OWL API enforces), so no reasoner is obliged to decide them. Throwing (JFact, HermiT on T2/T3b/T5) or warning and dropping axioms (Openllet) is acceptable. Answering CONSISTENT silently, with no warning, is a wrong answer to a question the reasoner chose to answer (HermiT on T3/T4, Konclude on T2–T5).
- **SABRINA's default profile decides T2–T5** with its certified engines: a refutation is sound whatever the role hierarchy, so `INCONSISTENT_ONTOLOGY` comes with `lean_verified: true`. The `owl2-dl-strict` profile applies the W3C admission check and rejects T2–T5.

To reproduce all seven verdicts automatically:

```bash
python3 benchmarks/sabrina-vs-reasoners/run_boundary_audit.py --out /tmp/boundary_audit.json
# Konclude is included when KONCLUDE_BIN points to it (or Konclude is on PATH)
KONCLUDE_BIN=/path/to/Konclude python3 benchmarks/sabrina-vs-reasoners/run_boundary_audit.py --out /tmp/boundary_audit.json
```

---

# Reasoner Incompleteness Counterexamples (`K1`)

## `K1_konclude_6333_incompleteness.ofn` (Konclude v0.7.0-1138 classification incompleteness)

- **Origin**: 1-minimal 11-axiom ALCIQ (SIQ) reduction of ORE 2015 `ore_ont_6333.ofn` (Dumontier Lab chemical ontology). Valid strict W3C OWL 2 DL.
- **Bug** (re-checked 2026-12-12; HermiT, JFact, Openllet and SABRINA all derive the subsumption): Konclude v0.7.0-1138 (`classification`, both `-w 1` and `-w 16`) misses the entailed subsumption `:Ketone ⊑ :AcylCompound`. It outputs 17 strict subsumptions instead of 18 (351 instead of 352 on full `ore_ont_6333.ofn`).
- **Self-contradiction in Konclude**: On the same file, Konclude infers `:KetoneGroup ⊑ :AcylGroup`, while having both `:Ketone ≡ :OrganicCompound ⊓ ∃ :hasPart . :KetoneGroup` and `:AcylCompound ≡ :OrganicCompound ⊓ ∃ :hasPart . :AcylGroup`. If you add `:Query ≡ :Ketone ⊓ ¬:AcylCompound`, Konclude itself classifies `:Query ≡ owl:Nothing`; likewise its `consistency` check finds the file plus `ClassAssertion(:Ketone :x) ClassAssertion(ObjectComplementOf(:AcylCompound) :x)` inconsistent.
- **Why the entailment holds (5-axiom minimal justification)**:
  1. `:Ketone ≡ :OrganicCompound ⊓ ∃ :hasPart . :KetoneGroup`
  2. `:AcylCompound ≡ :OrganicCompound ⊓ ∃ :hasPart . :AcylGroup`
  3. `:KetoneGroup ≡ :CarbonGroup ⊓ ∃ :hasSingleBondWith . (:CarbonAtom ⊓ ∃ :hasDoubleBondWith . :OxygenAtom ⊓ ∃ :hasSingleBondWith . :CarbonGroup ⊓ =2 :hasSingleBondWith . :CarbonAtom)`
  4. `:AcylGroup ≡ :OrganicGroup ⊓ ∃ :hasSingleBondWith . (:CarbonAtom ⊓ ∃ :hasDoubleBondWith . :OxygenAtom ⊓ ∃ :hasSingleBondWith . :OrganicGroup ⊓ ≥2 :hasSingleBondWith . ⊤)`
  5. `:CarbonGroup ⊑ :OrganicGroup`

  Any instance of `:KetoneGroup` is a `:CarbonGroup` (hence `:OrganicGroup`) with a `:hasSingleBondWith` edge to a `:CarbonAtom` having a double bond to `:OxygenAtom`, a single bond to `:CarbonGroup` (hence `:OrganicGroup`), and `=2 :hasSingleBondWith . :CarbonAtom` (hence `≥2 :hasSingleBondWith . ⊤`). So `:KetoneGroup ⊑ :AcylGroup`, which directly implies `:Ketone ⊑ :AcylCompound`.
- **Trigger**: The remaining 6 axioms (`SymmetricObjectProperty(:hasSingleBondWith)`, `:OrganicGroup ≡ :Alkyl ⊔ :Aryl ⊔ :HydrogenAtom`, `:Aryl`, `:OrganicCompound`, `:CarbonylGroup`, `:CarbonylCompound`) are all required to trigger the missed subsumption in Konclude. Dropping any single axiom of the 11 causes Konclude to recover `:Ketone ⊑ :AcylCompound`. This points to a flaw in Konclude's saturation/model-merging possible-subsumer pruning under symmetric roles and qualified cardinalities.

To reproduce with SABRINA and Konclude:

```bash
# SABRINA (Lean-verified: 18 strict subsumptions, including :Ketone ⊑ :AcylCompound)
.lake/build/bin/sabrina-query --strict-owl2dl --classify counterexamples/K1_konclude_6333_incompleteness.ofn --workers 16
.lake/build/bin/sabrina-query --explain counterexamples/K1_konclude_6333_incompleteness.ofn \
  --query 'SubClassOf(:Ketone :AcylCompound)' --workers 16

# Konclude v0.7.0-1138 (misses :Ketone ⊑ :AcylCompound on both -w 1 and -w 16)
Konclude classification -i counterexamples/K1_konclude_6333_incompleteness.ofn -o /tmp/konc_k1.owl -w 1
```
