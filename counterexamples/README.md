# Role-Hierarchy Boundary Counterexamples (`T1`–`T5`)

Standalone OWL 2 Functional-Style Syntax (`.ofn`) ontologies accompanying the paper's Proposition on literal W3C §11.1–§11.2 undecidability and the cross-reasoner empirical audit. Every ontology in this directory is mathematically **UNSATISFIABLE** under W3C OWL 2 Direct Semantics.

| File | Valid W3C OWL 2 DL? | Passes Literal §11.1–§11.2? | Ground Truth | OWL API 5.1.20 | JFact 5.0.3 | HermiT 1.4.5.519 | Openllet 2.6.5 | SABRINA (Lean 4) |
|---|:---:|:---:|:---:|---|---|---|---|---|
| `T1_acyclic_valid_owl2dl.ofn` | **Yes** | **Yes** | **UNSAT** | `inProfile=true` | **UNSAT** | **CONSISTENT (bug)** | **CONSISTENT (bug)** | **UNSAT (20.0 ms)** |
| `T1b_acyclic_2way_inverse.ofn` | **Yes** | **Yes** | **UNSAT** | `inProfile=true` | **UNSAT** | **UNSAT** | **CONSISTENT (bug)** | **UNSAT (21.2 ms)** |
| `T2_fwd_mixed_cycle.ofn` | No (mixed cycle) | **Yes** | **UNSAT** | Rejects | Throws (cycle) | Throws (not reg.) | Warns/drops -> **CONS.** | Rejects (Thm. 2) |
| `T3b_inv_2way_mixed_cycle.ofn` | No (mixed cycle) | **Yes** | **UNSAT** | Rejects | Throws (cycle) | Throws (not reg.) | Warns/drops -> **CONS.** | Rejects (Thm. 2) |
| `T3_inv_1way_mixed_cycle.ofn` | No (mixed cycle) | **Yes** | **UNSAT** | Rejects | Throws (cycle) | **CONSISTENT (bug)** | Warns/drops -> **CONS.** | Rejects (Thm. 2) |
| `T4_prop1_cfg_intersection.ofn` | No (mixed cycle) | **Yes** | **UNSAT** | Rejects | Throws (cycle) | **CONSISTENT (bug)** | Warns/drops -> **CONS.** | Rejects (Thm. 2) |
| `T5_fwd_cfg_intersection.ofn` | No (mixed cycle) | **Yes** | **UNSAT** | Rejects | Throws (cycle) | Throws (not reg.) | Warns/drops -> **CONS.** | Rejects (Thm. 2) |

To reproduce all seven verdicts automatically:

```bash
python3 benchmarks/sabrina-vs-reasoners/run_boundary_audit.py --out /tmp/boundary_audit.json
```

---

# Reasoner Incompleteness Counterexamples (`K1`)

## `K1_konclude_6333_incompleteness.ofn` (Konclude v0.7.0-1138 classification incompleteness)

- **Origin**: 1-minimal 11-axiom ALCIQ (SIQ) reduction of ORE 2015 `ore_ont_6333.ofn` (Dumontier Lab chemical ontology). Valid strict W3C OWL 2 DL.
- **Bug**: Konclude v0.7.0-1138 (`classification`, both `-w 1` and `-w 16`) misses the entailed subsumption `:Ketone ⊑ :AcylCompound`. It outputs 17 strict subsumptions instead of 18 (351 instead of 352 on full `ore_ont_6333.ofn`).
- **Self-contradiction in Konclude**: On the same file, Konclude infers `:KetoneGroup ⊑ :AcylGroup`, while having both `:Ketone ≡ :OrganicCompound ⊓ ∃ :hasPart . :KetoneGroup` and `:AcylCompound ≡ :OrganicCompound ⊓ ∃ :hasPart . :AcylGroup`. If you add `:Query ≡ :Ketone ⊓ ¬:AcylCompound`, Konclude itself classifies `:Query ≡ owl:Nothing`.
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
