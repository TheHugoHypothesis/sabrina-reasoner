import Sabrina.Strategy.Pipeline.ELABox
import Sabrina.Logics.RoleChains.Regularity
import Sabrina.Observability.Trace

/-! # Compact EL classification for `--summary-only`

Collects the named classes and normalizes in parallel chunks, then runs `classifyParallelELCore` (or
its simple-ABox variant). `classifyOntologyCompactELRuntime_correct`: the answer is exact for the
ontology and its named classes, under every datatype map. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.EL
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL (CompactELHierarchy CompactCorrect)

def checkELRegular (elAxs : List ELAxiom) : Bool := Id.run do
  let mut rules : Sabrina.ALC.RoleTheory := []
  let mut chains : List RoleChains.Chain := []
  for ax in elAxs do
    match ax with
    | .roleSub r s => rules := ⟨(r, false), (s, false)⟩ :: rules
    | .roleChain r1 r2 s => chains := RoleChains.Chain.named [r1, r2] s :: chains
    | _ => pure ()
  return RoleChains.checkInferredRank rules chains

/-- Contiguous chunks of `size` elements, at most `k + 1` of them. -/
def chunksOf {α : Type} (size : Nat) : Nat → List α → List (List α)
  | _, [] => []
  | 0, xs => [xs]
  | k + 1, x :: xs => (x :: xs).take size :: chunksOf size k ((x :: xs).drop size)

theorem chunksOf_flatten {α : Type} (size : Nat) : ∀ (k : Nat) (xs : List α),
    (chunksOf size k xs).flatten = xs
  | k, [] => by cases k <;> rfl
  | 0, x :: xs => by simp [chunksOf]
  | k + 1, x :: xs => by
    rw [chunksOf, List.flatten_cons, chunksOf_flatten size k, List.take_append_drop]

/-- `xs` in about `numWorkers` chunks (one chunk when it is short). -/
def splitChunks {α : Type} (xs : List α) (numWorkers : Nat) : List (List α) :=
  if numWorkers ≤ 1 || xs.length < 4096 then [xs]
  else chunksOf ((xs.length + numWorkers - 1) / numWorkers) numWorkers xs

theorem splitChunks_flatten {α : Type} (xs : List α) (w : Nat) : (splitChunks xs w).flatten = xs := by
  unfold splitChunks
  split
  · simp
  · exact chunksOf_flatten _ _ _

/-! ### Named classes, collected in parallel -/

@[inline] private def bucketOf (k : Nat) (c : IRI) : Nat := (hash c).toNat % k

/-- Add `c` to its hash bucket, unless it is `owl:Thing` or `owl:Nothing`. -/
@[inline] private def addToBucket (k : Nat) (B : Array (Array IRI)) (c : IRI) : Array (Array IRI) :=
  if c == thing || c == nothing then B else B.modify (bucketOf k c) (·.push c)

private def bucketAxioms (k : Nat) (chunk : List Axiom) : Array (Array IRI) :=
  chunk.foldl (fun B ax => (StrictTyping.axiomClasses ax).foldl (addToBucket k) B)
    (Array.replicate k #[])

private def bucketDecls (k : Nat) (decls : List FunctionalSyntax.EntityDecl) : Array (Array IRI) :=
  decls.foldl (fun B d => if d.kind == .cls then addToBucket k B d.iri else B) (Array.replicate k #[])

@[inline] private def dedupStep (acc : Std.HashSet IRI × Array IRI) (c : IRI) :
    Std.HashSet IRI × Array IRI :=
  if acc.1.contains c then acc else (acc.1.insert c, acc.2.push c)

/-- The classes in bucket `b` of all tables, without duplicates. -/
private def dedupBucket (tables : List (Array (Array IRI))) (b : Nat) : Array IRI :=
  (tables.foldl (fun acc B => (B.getD b #[]).foldl dedupStep acc) ({}, #[])).2

/-- Parallel hash-partitioned named-class collector: every chunk sorts its classes into hash
    buckets, and the buckets, which share no class, are deduplicated independently. -/
def collectNamedClassesPar (chunks : List (List Axiom))
    (decls : List FunctionalSyntax.EntityDecl) : List IRI :=
  let k := 16
  let tasks := chunks.map fun chunk => Task.spawn fun () => bucketAxioms k chunk
  let tables := bucketDecls k decls :: tasks.map Task.get
  let buckets := (List.range k).map fun b => Task.spawn fun () => dedupBucket tables b
  buckets.flatMap fun t => t.get.toList

/-- `B` has `k` buckets, holding exactly the classes that satisfy `P`, each in its own bucket. -/
private def Buckets (k : Nat) (B : Array (Array IRI)) (P : IRI → Prop) : Prop :=
  B.size = k ∧ ∀ b, b < k → ∀ c, c ∈ (B.getD b #[]).toList ↔ P c ∧ bucketOf k c = b

private theorem buckets_empty (k : Nat) : Buckets k (Array.replicate k #[]) fun _ => False :=
  ⟨by simp, fun b hb c => by simp [Array.getD_eq_getD_getElem?, hb]⟩

private theorem Buckets.congr {k : Nat} {B : Array (Array IRI)} {P Q : IRI → Prop}
    (h : Buckets k B P) (hPQ : ∀ c, P c ↔ Q c) : Buckets k B Q :=
  ⟨h.1, fun b hb c => by rw [h.2 b hb c, hPQ c]⟩

private theorem Buckets.add {k : Nat} (hk : 0 < k) {B : Array (Array IRI)} {P : IRI → Prop}
    (h : Buckets k B P) (c : IRI) :
    Buckets k (addToBucket k B c) fun x => P x ∨ (x = c ∧ x ≠ thing ∧ x ≠ nothing) := by
  unfold addToBucket
  split
  · rename_i hc
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    refine h.congr fun x => ⟨.inl, ?_⟩
    rintro (hx | ⟨rfl, h1, h2⟩)
    · exact hx
    · exact (hc.elim h1 h2).elim
  · rename_i hc
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
    refine ⟨by simp [h.1], fun b hb x => ?_⟩
    have hbB : b < B.size := h.1 ▸ hb
    have hold := h.2 b hb x
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hbB, Option.getD_some] at hold
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem hbB]
    by_cases hbc : bucketOf k c = b
    · simp only [hbc, ↓reduceIte, Option.map_some, Option.getD_some, Array.toList_push,
        List.mem_append, List.mem_singleton, hold]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨.inl h1, h2⟩
        · exact ⟨.inr ⟨rfl, hc⟩, hbc⟩
      · rintro ⟨h1 | ⟨rfl, _⟩, h2⟩
        · exact .inl ⟨h1, h2⟩
        · exact .inr rfl
    · simp only [hbc, ↓reduceIte, Option.getD_some, hold]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.inl h1, h2⟩
      · rintro ⟨h1 | ⟨rfl, _⟩, h2⟩
        · exact ⟨h1, h2⟩
        · exact absurd h2 hbc

/-- A named class other than the two built-in ones. -/
private def Proper (c : IRI) : Prop := c ≠ thing ∧ c ≠ nothing

private theorem Buckets.addList {k : Nat} (hk : 0 < k) : ∀ (xs : List IRI) {B : Array (Array IRI)}
    {P : IRI → Prop}, Buckets k B P →
      Buckets k (xs.foldl (addToBucket k) B) fun x => P x ∨ (x ∈ xs ∧ Proper x)
  | [], _, _, h => h.congr fun x => by simp
  | c :: xs, _, _, h => by
    rw [List.foldl_cons]
    refine (Buckets.addList hk xs (h.add hk c)).congr fun x => ?_
    rw [List.mem_cons, or_assoc]
    exact or_congr_right (or_and_right (a := x = c) (b := x ∈ xs) (c := Proper x)).symm

private theorem bucketAxioms_spec {k : Nat} (hk : 0 < k) (chunk : List Axiom) :
    Buckets k (bucketAxioms k chunk)
      fun c => (∃ a ∈ chunk, c ∈ StrictTyping.axiomClasses a) ∧ Proper c := by
  have key : ∀ (L : List Axiom) (B : Array (Array IRI)) (P : IRI → Prop), Buckets k B P →
      Buckets k (L.foldl (fun B ax => (StrictTyping.axiomClasses ax).foldl (addToBucket k) B) B)
        fun c => P c ∨ ((∃ a ∈ L, c ∈ StrictTyping.axiomClasses a) ∧ Proper c) := by
    intro L
    induction L with
    | nil => intro B P h; exact h.congr fun c => by simp
    | cons a L ih =>
      intro B P h
      rw [List.foldl_cons]
      refine (ih _ _ (h.addList hk _)).congr fun c => ?_
      simp only [List.mem_cons, exists_eq_or_imp]
      rw [or_assoc]
      exact or_congr_right or_and_right.symm
  exact (key chunk _ _ (buckets_empty k)).congr fun c => by simp

private theorem bucketDecls_spec {k : Nat} (hk : 0 < k) (decls : List FunctionalSyntax.EntityDecl) :
    Buckets k (bucketDecls k decls)
      fun c => (∃ d ∈ decls, d.kind = .cls ∧ d.iri = c) ∧ Proper c := by
  have key : ∀ (L : List FunctionalSyntax.EntityDecl) (B : Array (Array IRI)) (P : IRI → Prop),
      Buckets k B P →
      Buckets k (L.foldl (fun B d => if d.kind == .cls then addToBucket k B d.iri else B) B)
        fun c => P c ∨ ((∃ d ∈ L, d.kind = .cls ∧ d.iri = c) ∧ Proper c) := by
    intro L
    induction L with
    | nil => intro B P h; exact h.congr fun c => by simp
    | cons d L ih =>
      intro B P h
      rw [List.foldl_cons]
      split
      · rename_i hd
        refine (ih _ _ (h.add hk _)).congr fun c => ?_
        simp only [List.mem_cons, exists_eq_or_imp, eq_of_beq hd, true_and]
        rw [or_assoc, eq_comm (a := c)]
        exact or_congr_right (or_and_right (a := d.iri = c) (c := Proper c)).symm
      · rename_i hd
        refine (ih _ _ h).congr fun c => ?_
        have hd : ¬ d.kind = .cls := fun h => hd (by rw [h]; rfl)
        simp only [List.mem_cons, exists_eq_or_imp, hd, false_and, false_or]
  exact (key decls _ _ (buckets_empty k)).congr fun c => by simp

private theorem dedupBucket_mem (tables : List (Array (Array IRI))) (b : Nat) (c : IRI) :
    c ∈ (dedupBucket tables b).toList ↔ ∃ B ∈ tables, c ∈ (B.getD b #[]).toList := by
  have inner : ∀ (xs : List IRI) (acc : Std.HashSet IRI × Array IRI),
      (∀ x, acc.1.contains x = true ↔ x ∈ acc.2.toList) →
      (∀ x, (xs.foldl dedupStep acc).1.contains x = true ↔ x ∈ (xs.foldl dedupStep acc).2.toList) ∧
      (∀ x, x ∈ (xs.foldl dedupStep acc).2.toList ↔ x ∈ acc.2.toList ∨ x ∈ xs) := by
    intro xs
    induction xs with
    | nil => intro acc h; exact ⟨h, by simp⟩
    | cons y xs ih =>
      intro acc h
      rw [List.foldl_cons]
      by_cases hy : acc.1.contains y = true
      · have hs : dedupStep acc y = acc := by unfold dedupStep; rw [ite_eq_left hy]
        rw [hs]
        refine ⟨(ih acc h).1, fun x => ((ih acc h).2 x).trans ?_⟩
        rw [List.mem_cons]
        constructor
        · exact Or.imp id .inr
        · rintro (hx | rfl | hx)
          · exact .inl hx
          · exact .inl ((h _).mp hy)
          · exact .inr hx
      · have hs : dedupStep acc y = (acc.1.insert y, acc.2.push y) := by
          unfold dedupStep; rw [ite_eq_right hy]
        rw [hs]
        have h' : ∀ x, (acc.1.insert y).contains x = true ↔ x ∈ (acc.2.push y).toList := fun x => by
          rw [Std.HashSet.contains_insert, Array.toList_push, List.mem_append, List.mem_singleton,
            Bool.or_eq_true, beq_iff_eq, h x, or_comm, eq_comm]
        refine ⟨(ih _ h').1, fun x => ((ih _ h').2 x).trans ?_⟩
        rw [Array.toList_push, List.mem_append, List.mem_singleton, List.mem_cons, or_assoc]
  have key : ∀ (L : List (Array (Array IRI))) (acc : Std.HashSet IRI × Array IRI),
      (∀ x, acc.1.contains x = true ↔ x ∈ acc.2.toList) →
      (c ∈ (L.foldl (fun acc B => (B.getD b #[]).foldl dedupStep acc) acc).2.toList ↔
        c ∈ acc.2.toList ∨ ∃ B ∈ L, c ∈ (B.getD b #[]).toList) := by
    intro L
    induction L with
    | nil => intro acc _; simp
    | cons B L ih =>
      intro acc h
      rw [List.foldl_cons, ← Array.foldl_toList]
      obtain ⟨h1, h2⟩ := inner (B.getD b #[]).toList acc h
      rw [ih _ h1, h2 c]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
  unfold dedupBucket
  rw [key tables _ (fun x => by simp)]
  simp

/-- The parallel collector finds the classes `collectNamedClasses` finds. -/
theorem mem_collectNamedClassesPar {chunks : List (List Axiom)}
    {decls : List FunctionalSyntax.EntityDecl} {c : IRI} :
    c ∈ collectNamedClassesPar chunks decls ↔ c ∈ collectNamedClasses chunks.flatten decls := by
  have hk : 0 < 16 := by decide
  have hb : bucketOf 16 c < 16 := Nat.mod_lt _ hk
  unfold collectNamedClassesPar
  simp only [Task.spawn, List.map_map, List.flatMap_map, List.mem_flatMap, List.mem_range,
    dedupBucket_mem, List.mem_cons, exists_eq_or_imp, List.mem_map, Function.comp_apply]
  rw [mem_collectNamedClasses]
  have hD : ∀ b, b < 16 → (c ∈ ((bucketDecls 16 decls).getD b #[]).toList ↔ _) := fun b h =>
    (bucketDecls_spec hk decls).2 b h c
  have hA : ∀ chunk b, b < 16 → (c ∈ ((bucketAxioms 16 chunk).getD b #[]).toList ↔ _) :=
    fun chunk b h => (bucketAxioms_spec hk chunk).2 b h c
  constructor
  · rintro ⟨b, h, h' | ⟨_, ⟨chunk, hc, rfl⟩, h'⟩⟩
    · obtain ⟨⟨hd, hp⟩, _⟩ := (hD b h).mp h'
      exact ⟨hp, .inr hd⟩
    · obtain ⟨⟨⟨a, ha, hac⟩, hp⟩, _⟩ := (hA chunk b h).mp h'
      exact ⟨hp, .inl ⟨a, List.mem_flatten.mpr ⟨chunk, hc, ha⟩, hac⟩⟩
  · rintro ⟨hp, ⟨a, ha, hac⟩ | hd⟩
    · obtain ⟨chunk, hc, ha⟩ := List.mem_flatten.mp ha
      exact ⟨_, hb, .inr ⟨_, ⟨chunk, hc, rfl⟩, (hA chunk _ hb).mpr ⟨⟨⟨a, ha, hac⟩, hp⟩, rfl⟩⟩⟩
    · exact ⟨_, hb, .inl ((hD _ hb).mpr ⟨⟨hd, hp⟩, rfl⟩)⟩

/-- Fast parallel compact $\mathcal{EL}^{++}$ classifier for 100k–350k class ontologies:
    returns `CompactELHierarchy` without materializing flat `List (IRI × IRI)` subsumption pairs. -/
def classifyOntologyCompactELRuntime (o : Ontology)
    (decls : List FunctionalSyntax.EntityDecl := []) (numWorkers : Nat := 8) :
    Option CompactELHierarchy :=
  let chunks := splitChunks o numWorkers
  let namedClasses := Observability.timed "compact_el.collect"
    (fun _ => collectNamedClassesPar chunks decls)
    (fun cs => [("classes", .nat cs.length)])
  match Observability.timed "compact_el.normalize"
      (fun _ => normalizeELChunks chunks namedClasses)
      (fun r => [("axioms", .nat (match r with | some xs => xs.length | none => 0))]) with
  | some elAxs =>
    if Observability.timed "compact_el.regular" (fun _ => checkELRegular elAxs) (fun b => [("ok", .bool b)]) then
      Observability.timed "compact_el.parallel_el"
        (fun _ => ParallelEL.classifyParallelEL elAxs namedClasses numWorkers)
        (fun r => [("answered", .bool r.isSome)])
    else none
  | none =>
    ELABox.classifyCompactELWithSimpleABox o namedClasses numWorkers

/-- `h` is exact for `o` and lists its named classes, each once when `o` is consistent. -/
def CompactAnswer (dm : DatatypeMap) (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (h : CompactELHierarchy) : Prop :=
  ∃ NC, (∀ c, c ∈ NC ↔ c ∈ collectNamedClasses o decls) ∧ CompactCorrect dm o NC h

/-- **`classifyOntologyCompactELRuntime` is sound and complete** under every datatype map. -/
theorem classifyOntologyCompactELRuntime_correct {dm : DatatypeMap} {o : Ontology}
    {decls : List FunctionalSyntax.EntityDecl} {w : Nat} {h : CompactELHierarchy}
    (hcls : classifyOntologyCompactELRuntime o decls w = some h) : CompactAnswer dm o decls h := by
  unfold classifyOntologyCompactELRuntime at hcls
  simp only [Observability.timed_eq] at hcls
  refine ⟨collectNamedClassesPar (splitChunks o w) decls, fun c => ?_, ?_⟩
  · rw [mem_collectNamedClassesPar, splitChunks_flatten]
  · split at hcls
    · rename_i elAxs hn
      have hcls : (if checkELRegular elAxs = true then
          ParallelEL.classifyParallelEL elAxs (collectNamedClassesPar (splitChunks o w) decls) w
        else none) = some h := hcls
      by_cases hreg : checkELRegular elAxs = true
      · rw [ite_eq_left hreg] at hcls
        obtain ⟨⟨t, cert, h'⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp hcls
        have hnf := normalizeELChunks_normalForm (d := dm) hn
        rw [splitChunks_flatten] at hnf
        exact (ParallelEL.classifyParallelELCore_correct hc).1.transfer hnf.sat
          fun a ha b hb => hnf.sub ha hb
      · rw [ite_eq_right hreg] at hcls; cases hcls
    · exact ELABox.classifyCompactELWithSimpleABox_correct hcls

end Sabrina.OWL2.Classifiers
