import Sabrina.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.RoundTrip

namespace Sabrina.OWL2.SROIQD.Termination.SourceImport

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.WellFormed
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.XMLLiteral

/-! ### 5. Total Verified Multi-Document `owl:imports` Closure Resolver -/

/-- Canonical document identifier `"doc:<idx>"`, reusing `WiderData.natToDigits`
so injectivity follows from the decimal printer round trip. -/
def mkDocId (idx : Nat) : String :=
  "doc:" ++ String.ofList (natToChars idx)

structure LibraryEntry where
  key : IRI
  doc : SourceDocument
  deriving Repr, BEq

def parseLibrary (idx : Nat) : List (IRI × String) → Option (List LibraryEntry)
  | [] => some []
  | (key, text) :: rest =>
    (parseSourceDocument (mkDocId idx) text).bind fun doc =>
      (parseLibrary (idx + 1) rest).map fun entries =>
        ⟨key, doc⟩ :: entries

def docMatchesIRI (key? : Option IRI) (doc : SourceDocument) (target : IRI) : Bool :=
  key? == some target || doc.versionIRI == some target || doc.ontologyIRI == some target

def extractFirstBy (pred : LibraryEntry → Bool) :
    List LibraryEntry → Option (LibraryEntry × List LibraryEntry)
  | [] => none
  | e :: rest =>
    if pred e then some (e, rest)
    else (extractFirstBy pred rest).map fun (hit, rem') => (hit, e :: rem')

private theorem extractFirstBy_spec {pred : LibraryEntry → Bool} {rem rem' : List LibraryEntry}
    {hit : LibraryEntry} (h : extractFirstBy pred rem = some (hit, rem')) :
    pred hit = true ∧
    hit ∈ rem ∧
    (∀ e ∈ rem', e ∈ rem) ∧
    rem'.length < rem.length ∧
    ((rem.map (fun e => e.doc.docId)).Nodup →
      (hit.doc.docId :: rem'.map (fun e => e.doc.docId)).Nodup) := by
  induction rem generalizing rem' with
  | nil => simp [extractFirstBy] at h
  | cons e rest ih =>
    unfold extractFirstBy at h
    split at h
    · rename_i hpred
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hpred, List.mem_cons_self .., fun x hx => List.mem_cons_of_mem _ hx,
        Nat.lt_succ_self _, id⟩
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨⟨hit', rem1⟩, hrec, hpair⟩
      cases hpair
      obtain ⟨hpred, hmem, hsub, hlt, hnd⟩ := ih hrec
      refine ⟨hpred, List.mem_cons_of_mem _ hmem, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hsub x hx1)
      · simp only [List.length_cons]; omega
      · intro hndCons
        rw [List.map_cons, List.nodup_cons] at hndCons
        have hnd1 := hnd hndCons.2
        rw [List.nodup_cons] at hnd1
        rw [List.map_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, hnd1.2⟩
        · intro hIn
          rcases List.mem_cons.mp hIn with heq | hInRem1
          · exact hndCons.1 (heq ▸ List.mem_map_of_mem hmem)
          · exact hnd1.1 hInRem1
        · intro hInRem1
          obtain ⟨x, hxMem, hxEq⟩ := List.mem_map.mp hInRem1
          exact hndCons.1 (List.mem_map.mpr ⟨x, hsub x hxMem, hxEq⟩)

/-- Match an import target IRI against remaining library entries with W3C/SABRINA
priority: library key IRI, then declared `versionIRI`, then declared `ontologyIRI`. -/
def extractMatchingEntry (target : IRI) (rem : List LibraryEntry) :
    Option (LibraryEntry × List LibraryEntry) :=
  match extractFirstBy (fun e => e.key == target) rem with
  | some res => some res
  | none =>
    match extractFirstBy (fun e => e.doc.versionIRI == some target) rem with
    | some res => some res
    | none => extractFirstBy (fun e => e.doc.ontologyIRI == some target) rem

theorem extractMatchingEntry_spec {target : IRI} {rem rem' : List LibraryEntry}
    {hit : LibraryEntry} (h : extractMatchingEntry target rem = some (hit, rem')) :
    docMatchesIRI (some hit.key) hit.doc target = true ∧
    hit ∈ rem ∧
    (∀ e ∈ rem', e ∈ rem) ∧
    rem'.length < rem.length ∧
    ((rem.map (fun e => e.doc.docId)).Nodup →
      (hit.doc.docId :: rem'.map (fun e => e.doc.docId)).Nodup) := by
  unfold extractMatchingEntry at h
  cases h1 : extractFirstBy (fun e => e.key == target) rem with
  | some res =>
    rw [h1] at h; cases h
    obtain ⟨hp, hm, hs, hl, hn⟩ := extractFirstBy_spec h1
    exact ⟨by simp [docMatchesIRI, hp], hm, hs, hl, hn⟩
  | none =>
    rw [h1] at h
    cases h2 : extractFirstBy (fun e => e.doc.versionIRI == some target) rem with
    | some res =>
      rw [h2] at h; cases h
      obtain ⟨hp, hm, hs, hl, hn⟩ := extractFirstBy_spec h2
      exact ⟨by simp [docMatchesIRI, hp], hm, hs, hl, hn⟩
    | none =>
      rw [h2] at h
      obtain ⟨hp, hm, hs, hl, hn⟩ := extractFirstBy_spec h
      exact ⟨by simp [docMatchesIRI, hp], hm, hs, hl, hn⟩

/-- Total, fuel-free transitive `owl:imports` closure loop terminating on the
lexicographic measure `(rem.length, queue.length)`. -/
def resolveLoop (queue : List IRI) (loaded : List (Option IRI × SourceDocument))
    (rem : List LibraryEntry) : Option (List (Option IRI × SourceDocument)) :=
  match queue with
  | [] => some loaded
  | imp :: rest =>
    if loaded.any (fun p => docMatchesIRI p.1 p.2 imp) then
      resolveLoop rest loaded rem
    else
      match h : extractMatchingEntry imp rem with
      | none => none
      | some (entry, rem') =>
        have _ : rem'.length < rem.length := (extractMatchingEntry_spec h).2.2.2.1
        resolveLoop (rest ++ entry.doc.imports) (loaded ++ [(some entry.key, entry.doc)]) rem'
termination_by (rem.length, queue.length)

structure ResolvedImportClosure where
  root : SourceDocument
  entries : List (Option IRI × SourceDocument)
  deriving Repr

def ResolvedImportClosure.docs (c : ResolvedImportClosure) : List SourceDocument :=
  c.entries.map Prod.snd

def ResolvedImportClosure.flattened (c : ResolvedImportClosure) : Ontology :=
  flattenDocs (c.docs.map (·.ontology))

/-- Total verified `owl:imports` closure resolver from raw `.ofn` source text
and a library of `(keyIRI, ofnText)` source documents. -/
def resolveSourceImports (rootOFN : String) (library : List (IRI × String)) :
    Option ResolvedImportClosure :=
  (parseSourceDocument (mkDocId 0) rootOFN).bind fun rootDoc =>
    (parseLibrary 1 library).bind fun parsedLib =>
      (resolveLoop rootDoc.imports [(none, rootDoc)] parsedLib).map fun loaded =>
        ⟨rootDoc, loaded⟩

/-- A path of import requests from the root through the supplied catalog.
Each edge records the IRI used to match the target. -/
inductive ImportReachable (root : SourceDocument) (catalog : List LibraryEntry) :
    (Option IRI × SourceDocument) → Prop where
  | rootEntry : ImportReachable root catalog (none, root)
  | importEntry {source : Option IRI × SourceDocument} {target : LibraryEntry} {iri : IRI} :
      ImportReachable root catalog source → iri ∈ source.2.imports →
      target ∈ catalog → docMatchesIRI (some target.key) target.doc iri = true →
      ImportReachable root catalog (some target.key, target.doc)

/-! ### 6. End-to-End Source + Import-Closure Conformance Decision Adapters -/

def decideParsedClosure? (decideOntology : Ontology → Option Bool) (rootOFN : String) (library : List (IRI × String)) :
    Option (ResolvedImportClosure × Bool) :=
  (resolveSourceImports rootOFN library).bind fun closure =>
    if ontologyXMLLiteralsValid true closure.flattened then
      (decideOntology closure.flattened).map fun b => (closure, b)
    else none

/-- Resolve the source import closure and decide it using the wider typed adapter,
which includes the universal object fragment. -/
def decideSourceClosure? (rootOFN : String) (library : List (IRI × String)) :
    Option (ResolvedImportClosure × Bool) :=
  decideParsedClosure? decideWithWiderDataRanges? rootOFN library

def decideObjectSourceClosure? := decideParsedClosure? ObjectRoleBounds.decideObjectHierarchy?

/-- The universal decision alone, for callers with an existing ranked path. -/
def decideUniversalSourceClosure? (rootOFN : String) (library : List (IRI × String)) :
    Option (ResolvedImportClosure × Bool) :=
  decideParsedClosure? OWLUniversal.decideUniversalOntology? rootOFN library

/-- Parse a standalone subclass query with the root document's prefixes.
The query may declare additional prefixes. -/
def parseSourceSubclass (prefixes : PrefixMap) (input : String) : Option (ClassExpr × ClassExpr) := do
  let tokens ← tokenizeTotal input
  let (prefixes, rest) ← parsePrefixDeclsTotal (tokens.length + 1) prefixes tokens
  match parseAxiomTotal "query" prefixes (rest.length + 1) rest with
  | some (some (.subClassOf a b), []) => some (a, b)
  | _ => none

/-- Decide a supported subclass query against the full resolved import closure. -/
def decideSourceSubclassUsing? (solve : Ontology → ClassExpr → ClassExpr → Option Sabrina.ALC.InclusionVerdict)
    (rootOFN query : String) (library : List (IRI × String)) :
    Option (ResolvedImportClosure × (ClassExpr × ClassExpr) × Sabrina.ALC.InclusionVerdict) :=
  (resolveSourceImports rootOFN library).bind fun closure =>
    if ontologyXMLLiteralsValid true closure.flattened then
      (parseSourceSubclass closure.root.prefixes query).bind fun (a, b) =>
        (solve closure.flattened a b).map fun v =>
          (closure, (a, b), v)
    else none

def decideUniversalSourceSubclass? := decideSourceSubclassUsing? OWLUniversal.decideUniversalSubclass?

def decideObjectSourceSubclass? := decideSourceSubclassUsing? OWLUniversal.decideObjectSubclass?

/-- Stricter end-to-end conformance adapter additionally gating on
`WellFormed.checkWellFormedOntology` (reserved vocabulary, arities, literal/facet
validity, simple-role restriction, and regular role hierarchy). -/
def decideWellFormedSourceClosure? (rootOFN : String) (library : List (IRI × String)) :
    Option (ResolvedImportClosure × Bool) :=
  (resolveSourceImports rootOFN library).bind fun closure =>
    if checkWellFormedOntology closure.flattened && ontologyXMLLiteralsValid true closure.flattened then
      (decideWithWiderDataRanges? closure.flattened).map fun b => (closure, b)
    else none

/-- Resolve, check, and decide a source import closure in the admitted real fragment. -/
def decideRealSourceClosure? (rootOFN : String) (library : List (IRI × String)) :
    Option (ResolvedImportClosure × Bool) :=
  (resolveSourceImports rootOFN library).bind fun closure =>
    if checkWellFormedOntology closure.flattened && ontologyXMLLiteralsValid true closure.flattened then
      (decideRealOntology? closure.flattened).map fun b => (closure, b)
    else none

end Sabrina.OWL2.SROIQD.Termination.SourceImport
