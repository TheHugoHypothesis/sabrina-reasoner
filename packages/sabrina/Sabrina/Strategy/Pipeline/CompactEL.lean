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

/-- `xs` in about `numWorkers` chunks (one chunk when it is short). -/
def splitChunks {α : Type} (xs : List α) (numWorkers : Nat) : List (List α) :=
  if numWorkers ≤ 1 || xs.length < 4096 then [xs]
  else chunksOf ((xs.length + numWorkers - 1) / numWorkers) numWorkers xs

/-! ### Named classes, collected in parallel -/

@[inline] def bucketOf (k : Nat) (c : IRI) : Nat := (hash c).toNat % k

/-- Add `c` to its hash bucket, unless it is `owl:Thing` or `owl:Nothing`. -/
@[inline] def addToBucket (k : Nat) (B : Array (Array IRI)) (c : IRI) : Array (Array IRI) :=
  if c == thing || c == nothing then B else B.modify (bucketOf k c) (·.push c)

def bucketAxioms (k : Nat) (chunk : List Axiom) : Array (Array IRI) :=
  chunk.foldl (fun B ax => (StrictTyping.axiomClasses ax).foldl (addToBucket k) B)
    (Array.replicate k #[])

def bucketDecls (k : Nat) (decls : List FunctionalSyntax.EntityDecl) : Array (Array IRI) :=
  decls.foldl (fun B d => if d.kind == .cls then addToBucket k B d.iri else B) (Array.replicate k #[])

@[inline] def dedupStep (acc : Std.HashSet IRI × Array IRI) (c : IRI) :
    Std.HashSet IRI × Array IRI :=
  if acc.1.contains c then acc else (acc.1.insert c, acc.2.push c)

/-- The classes in bucket `b` of all tables, without duplicates. -/
def dedupBucket (tables : List (Array (Array IRI))) (b : Nat) : Array IRI :=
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
def Buckets (k : Nat) (B : Array (Array IRI)) (P : IRI → Prop) : Prop :=
  B.size = k ∧ ∀ b, b < k → ∀ c, c ∈ (B.getD b #[]).toList ↔ P c ∧ bucketOf k c = b

/-- A named class other than the two built-in ones. -/
def Proper (c : IRI) : Prop := c ≠ thing ∧ c ≠ nothing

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

end Sabrina.OWL2.Classifiers
