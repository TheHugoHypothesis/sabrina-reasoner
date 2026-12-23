import Sabrina.Frontend.IO.RDF.Graph
import Proofs.Frontend.IO.FunctionalSyntax

/-! Proofs about `Sabrina.Frontend.IO.RDF.Graph`. -/

namespace Sabrina.OWL2.RDF

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax

private theorem findObject_cons_eq (t : RDFTriple) (ts : List RDFTriple)
    (hs : t.subject = s) (hp : t.predicate = p) :
    findObject (t :: ts) s p = some t.object := by
  simp [findObject, List.find?, hs, hp]

private theorem findObject_cons_ne (t : RDFTriple) (ts : List RDFTriple)
    (h : ¬ (t.subject = s ∧ t.predicate = p)) :
    findObject (t :: ts) s p = findObject ts s p := by
  have hb : (t.subject == s && t.predicate == p) = false := by
    cases h1 : (t.subject == s) <;> cases h2 : (t.predicate == p)
    · rfl
    · rfl
    · rfl
    · exact absurd ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩ h
  simp [findObject, List.find?, hb]

private theorem findObject_append_left (ts1 ts2 : List RDFTriple) (s : RDFTerm) (p : IRI)
    (h : ∀ t ∈ ts1, t.subject ≠ s) :
    findObject (ts1 ++ ts2) s p = findObject ts2 s p := by
  induction ts1 with
  | nil => rfl
  | cons t ts1 ih =>
    rw [List.cons_append, findObject_cons_ne]
    · exact ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    · rintro ⟨heq, _⟩
      exact h t (List.mem_cons_self ..) heq

private theorem parseRDFListAux_encode_prefix (mkId : Nat → String)
    (hinj : ∀ i j, mkId i = mkId j → i = j) (xs : List RDFTerm)
    (idx fuel : Nat) (hfuel : xs.length < fuel)
    (pre suf : List RDFTriple)
    (hpre : ∀ t ∈ pre, ∀ k ≥ idx, t.subject ≠ .bnode (mkId k)) :
    parseRDFListAux (pre ++ (encodeRDFListWith mkId idx xs).2.1 ++ suf) fuel
      (encodeRDFListWith mkId idx xs).1 = some xs := by
  induction xs generalizing idx fuel pre with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp [encodeRDFListWith, parseRDFListAux]
  | cons x xs ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at hfuel
      simp only [encodeRDFListWith]
      have hneNil : (RDFTerm.bnode (mkId idx) == RDFTerm.iri rdfNil) = false := by simp
      simp only [parseRDFListAux, hneNil, Bool.false_eq_true, ↓reduceIte]
      have h1 : findObject (pre ++ (⟨.bnode (mkId idx), rdfFirst, x⟩ ::
          ⟨.bnode (mkId idx), rdfRest, (encodeRDFListWith mkId (idx + 1) xs).1⟩ ::
          (encodeRDFListWith mkId (idx + 1) xs).2.1) ++ suf)
          (.bnode (mkId idx)) rdfFirst = some x := by
        rw [List.append_assoc, findObject_append_left pre _ _ _ (fun t ht => hpre t ht idx (Nat.le_refl _))]
        rw [List.cons_append]
        exact findObject_cons_eq _ _ rfl rfl
      have h2 : findObject (pre ++ (⟨.bnode (mkId idx), rdfFirst, x⟩ ::
          ⟨.bnode (mkId idx), rdfRest, (encodeRDFListWith mkId (idx + 1) xs).1⟩ ::
          (encodeRDFListWith mkId (idx + 1) xs).2.1) ++ suf)
          (.bnode (mkId idx)) rdfRest = some (encodeRDFListWith mkId (idx + 1) xs).1 := by
        rw [List.append_assoc, findObject_append_left pre _ _ _ (fun t ht => hpre t ht idx (Nat.le_refl _))]
        rw [List.cons_append, findObject_cons_ne]
        · rw [List.cons_append]
          exact findObject_cons_eq _ _ rfl rfl
        · intro ⟨_, hp⟩
          exact absurd hp (show rdfFirst ≠ rdfRest by decide)
      rw [h1, h2]
      dsimp only
      let pre' := pre ++ [⟨.bnode (mkId idx), rdfFirst, x⟩,
        ⟨.bnode (mkId idx), rdfRest, (encodeRDFListWith mkId (idx + 1) xs).1⟩]
      have hassoc : pre ++ (⟨.bnode (mkId idx), rdfFirst, x⟩ ::
          ⟨.bnode (mkId idx), rdfRest, (encodeRDFListWith mkId (idx + 1) xs).1⟩ ::
          (encodeRDFListWith mkId (idx + 1) xs).2.1) ++ suf =
          pre' ++ (encodeRDFListWith mkId (idx + 1) xs).2.1 ++ suf := by
        simp [pre', List.append_assoc]
      rw [hassoc]
      have hpre' : ∀ t ∈ pre', ∀ k ≥ idx + 1, t.subject ≠ .bnode (mkId k) := by
        intro t ht k hk
        simp only [pre', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with ht | rfl | rfl
        · exact hpre t ht k (Nat.le_trans (Nat.le_succ _) hk)
        · intro h; injection h with heq; have := hinj idx k heq; omega
        · intro h; injection h with heq; have := hinj idx k heq; omega
      rw [ih (idx + 1) f (by omega) pre' hpre']
      rfl

private theorem encodeRDFListWith_length (mkId : Nat → String) (idx : Nat) (xs : List RDFTerm) :
    (encodeRDFListWith mkId idx xs).2.1.length = 2 * xs.length := by
  induction xs generalizing idx with
  | nil => simp [encodeRDFListWith]
  | cons x xs ih =>
    simp only [encodeRDFListWith, List.length_cons, ih]
    omega

/-- Kernel-checked round-trip theorem: encoding any list of `RDFTerm`s into
`rdf:first`/`rdf:rest`/`rdf:nil` triples with any injective blank-node allocator
and decoding with `parseRDFList` recovers the exact original list. -/
theorem parseRDFList_encodeRDFListWith (mkId : Nat → String)
    (hinj : ∀ i j, mkId i = mkId j → i = j) (idx : Nat) (xs : List RDFTerm) :
    let res := encodeRDFListWith mkId idx xs
    parseRDFList res.2.1 res.1 = some xs := by
  dsimp only [parseRDFList]
  have hlen := encodeRDFListWith_length mkId idx xs
  have h := parseRDFListAux_encode_prefix mkId hinj xs idx
    ((encodeRDFListWith mkId idx xs).2.1.length + 1)
    (by omega) [] [] (by intro t ht; cases ht)
  simpa using h

#print axioms parseRDFList_encodeRDFListWith

end Sabrina.OWL2.RDF
