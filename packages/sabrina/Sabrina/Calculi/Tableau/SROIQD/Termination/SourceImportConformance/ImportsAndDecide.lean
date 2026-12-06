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

theorem mkDocId_injective {m n : Nat} (h : mkDocId m = mkDocId n) : m = n := by
  have hlist := congrArg String.toList h
  simp only [mkDocId, String.toList_append, String.toList_ofList] at hlist
  have hdig : natToChars m = natToChars n := List.append_cancel_left hlist
  have hdec := congrArg (fun cs => parseNatStr (String.ofList cs)) hdig
  simpa only [parseNatStr_natToChars, Option.some.injEq] using hdec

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

private theorem parseLibrary_spec :
    ∀ (idx : Nat) (lib : List (IRI × String)) (entries : List LibraryEntry),
      parseLibrary idx lib = some entries →
      (entries.map (fun e => e.doc.docId)).Nodup ∧
      (∀ e ∈ entries,
        (∃ k ≥ idx, e.doc.docId = mkDocId k ∧
          ∃ txt, (e.key, txt) ∈ lib ∧ parseSourceDocument (mkDocId k) txt = some e.doc) ∧
        docInScope e.doc.docId e.doc.ontology = true) := by
  intro idx lib
  induction lib generalizing idx with
  | nil =>
    intro entries h
    simp only [parseLibrary, Option.some.injEq] at h
    subst h; simp
  | cons pair rest ih =>
    rcases pair with ⟨key, text⟩
    intro entries h
    simp only [parseLibrary, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨doc, hdoc, tail, htail, rfl⟩
    obtain ⟨hdocId, hdocScope⟩ := parseSourceDocument_inScope hdoc
    obtain ⟨hndTail, hspecTail⟩ := ih (idx + 1) tail htail
    constructor
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hndTail⟩
      intro hmem
      obtain ⟨e, heMem, heEq⟩ := List.mem_map.mp hmem
      obtain ⟨⟨k, hkGe, hkId, _⟩, _⟩ := hspecTail e heMem
      have heq : k = idx := mkDocId_injective (hkId.symm.trans (heEq.trans hdocId))
      omega
    · intro e heMem
      rcases List.mem_cons.mp heMem with rfl | heTail
      · exact ⟨⟨idx, Nat.le_refl _, hdocId, text, List.mem_cons_self .., hdoc⟩,
          by simpa [hdocId] using hdocScope⟩
      · obtain ⟨⟨k, hkGe, hkId, txt, htxtMem, htxtParse⟩, hsc⟩ := hspecTail e heTail
        exact ⟨⟨k, by omega, hkId, txt, List.mem_cons_of_mem _ htxtMem, htxtParse⟩, hsc⟩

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

private theorem extractMatchingEntry_spec {target : IRI} {rem rem' : List LibraryEntry}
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

private theorem resolveLoop_inv
    (queue : List IRI) (loaded : List (Option IRI × SourceDocument)) (rem : List LibraryEntry)
    (loadedFinal : List (Option IRI × SourceDocument))
    (hres : resolveLoop queue loaded rem = some loadedFinal)
    (hnd : (loaded.map (·.2.docId) ++ rem.map (·.doc.docId)).Nodup)
    (hscopeL : ∀ p ∈ loaded, docInScope p.2.docId p.2.ontology = true)
    (hscopeR : ∀ e ∈ rem, docInScope e.doc.docId e.doc.ontology = true)
    (hclosed : ∀ p ∈ loaded, ∀ imp ∈ p.2.imports,
      imp ∈ queue ∨ ∃ q ∈ loaded, docMatchesIRI q.1 q.2 imp = true) :
    (loadedFinal.map (·.2.docId)).Nodup ∧
    (∀ p ∈ loaded, p ∈ loadedFinal) ∧
    (∀ p ∈ loadedFinal, p ∈ loaded ∨ ∃ e ∈ rem, p = (some e.key, e.doc)) ∧
    (∀ p ∈ loadedFinal, docInScope p.2.docId p.2.ontology = true) ∧
    (∀ p ∈ loadedFinal, ∀ imp ∈ p.2.imports, ∃ q ∈ loadedFinal, docMatchesIRI q.1 q.2 imp = true) := by
  cases queue with
  | nil =>
    rw [resolveLoop] at hres
    cases hres
    refine ⟨(List.nodup_append.mp hnd).1, fun _ h => h, fun _ h => Or.inl h, hscopeL, ?_⟩
    intro p hp imp himp
    rcases hclosed p hp imp himp with hnil | hhit
    · cases hnil
    · exact hhit
  | cons imp rest =>
    rw [resolveLoop] at hres
    split at hres
    · rename_i hany
      obtain ⟨qHit, hqHitMem, hqHitMatch⟩ := List.any_eq_true.mp hany
      have hclosed' : ∀ p ∈ loaded, ∀ tgt ∈ p.2.imports,
          tgt ∈ rest ∨ ∃ q ∈ loaded, docMatchesIRI q.1 q.2 tgt = true := by
        intro p hp tgt htgt
        rcases hclosed p hp tgt htgt with hInQ | hHit
        · rcases List.mem_cons.mp hInQ with rfl | hInRest
          · exact Or.inr ⟨qHit, hqHitMem, hqHitMatch⟩
          · exact Or.inl hInRest
        · exact Or.inr hHit
      exact resolveLoop_inv rest loaded rem loadedFinal hres hnd hscopeL hscopeR hclosed'
    · split at hres
      · cases hres
      · rename_i entry rem' hextr
        obtain ⟨hmatch, hmem, hsub, hlt, hndMove⟩ := extractMatchingEntry_spec hextr
        have hndSplit := List.nodup_append.mp hnd
        have hndEntryRem' := hndMove hndSplit.2.1
        have hnd' : ((loaded ++ [(some entry.key, entry.doc)]).map (·.2.docId) ++
            rem'.map (·.doc.docId)).Nodup := by
          rw [List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
          rw [List.nodup_append]
          refine ⟨hndSplit.1, hndEntryRem', ?_⟩
          intro a ha b hb
          rcases List.mem_cons.mp hb with rfl | hbRem'
          · exact hndSplit.2.2 a ha entry.doc.docId (List.mem_map_of_mem hmem)
          · obtain ⟨x, hxMem, rfl⟩ := List.mem_map.mp hbRem'
            exact hndSplit.2.2 a ha x.doc.docId (List.mem_map_of_mem (hsub x hxMem))
        have hscopeL' : ∀ p ∈ loaded ++ [(some entry.key, entry.doc)],
            docInScope p.2.docId p.2.ontology = true := by
          intro p hp
          rcases List.mem_append.mp hp with hpL | hpE
          · exact hscopeL p hpL
          · simp only [List.mem_singleton] at hpE; subst hpE; exact hscopeR entry hmem
        have hscopeR' : ∀ e ∈ rem', docInScope e.doc.docId e.doc.ontology = true :=
          fun e he => hscopeR e (hsub e he)
        have hclosed' : ∀ p ∈ loaded ++ [(some entry.key, entry.doc)], ∀ tgt ∈ p.2.imports,
            tgt ∈ rest ++ entry.doc.imports ∨
              ∃ q ∈ loaded ++ [(some entry.key, entry.doc)], docMatchesIRI q.1 q.2 tgt = true := by
          intro p hp tgt htgt
          rcases List.mem_append.mp hp with hpL | hpE
          · rcases hclosed p hpL tgt htgt with hInQ | ⟨q, hqL, hqM⟩
            · rcases List.mem_cons.mp hInQ with rfl | hInRest
              · exact Or.inr ⟨(some entry.key, entry.doc), by simp, hmatch⟩
              · exact Or.inl (List.mem_append_left _ hInRest)
            · exact Or.inr ⟨q, List.mem_append_left _ hqL, hqM⟩
          · simp only [List.mem_singleton] at hpE; subst hpE
            exact Or.inl (List.mem_append_right _ htgt)
        obtain ⟨hndF, hpreF, hsrcF, hscF, hclF⟩ :=
          resolveLoop_inv (rest ++ entry.doc.imports) (loaded ++ [(some entry.key, entry.doc)])
            rem' loadedFinal hres hnd' hscopeL' hscopeR' hclosed'
        refine ⟨hndF, fun p hp => hpreF p (List.mem_append_left _ hp), ?_, hscF, hclF⟩
        intro p hpF
        rcases hsrcF p hpF with hpL' | ⟨e, heRem', heq⟩
        · rcases List.mem_append.mp hpL' with hpL | hpE
          · exact Or.inl hpL
          · simp only [List.mem_singleton] at hpE; exact Or.inr ⟨entry, hmem, hpE⟩
        · exact Or.inr ⟨e, hsub e heRem', heq⟩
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

theorem resolveSourceImports_spec
    {rootOFN : String} {library : List (IRI × String)} {closure : ResolvedImportClosure}
    (h : resolveSourceImports rootOFN library = some closure) :
    parseSourceDocument (mkDocId 0) rootOFN = some closure.root ∧
    (none, closure.root) ∈ closure.entries ∧
    closure.root ∈ closure.docs ∧
    (closure.docs.map (·.docId)).Nodup ∧
    (∀ d ∈ closure.docs, docInScope d.docId d.ontology = true) ∧
    (∀ p ∈ closure.entries,
      p = (none, closure.root) ∨
      ∃ k ≥ 1, ∃ key txt, (key, txt) ∈ library ∧
        parseSourceDocument (mkDocId k) txt = some p.2 ∧ p.1 = some key) ∧
    (∀ p ∈ closure.entries, ∀ imp ∈ p.2.imports,
      ∃ q ∈ closure.entries, docMatchesIRI q.1 q.2 imp = true) := by
  simp only [resolveSourceImports, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨rootDoc, hroot, parsedLib, hlib, loaded, hloop, rfl⟩
  obtain ⟨hrootId, hrootScope⟩ := parseSourceDocument_inScope hroot
  obtain ⟨hndLib, hspecLib⟩ := parseLibrary_spec 1 library parsedLib hlib
  have hndInit : (([(none, rootDoc)] : List (Option IRI × SourceDocument)).map (·.2.docId) ++ parsedLib.map (·.doc.docId)).Nodup := by
    simp only [List.map_singleton, List.singleton_append, List.nodup_cons]
    refine ⟨?_, hndLib⟩
    intro hmem
    obtain ⟨e, heMem, heEq⟩ := List.mem_map.mp hmem
    obtain ⟨⟨k, hkGe, hkId, _⟩, _⟩ := hspecLib e heMem
    have : k = 0 := mkDocId_injective (hkId.symm.trans (heEq.trans hrootId))
    omega
  have hscInitL : ∀ p ∈ ([(none, rootDoc)] : List (Option IRI × SourceDocument)),
      docInScope p.2.docId p.2.ontology = true := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp
    simpa [hrootId] using hrootScope
  have hscInitR : ∀ e ∈ parsedLib, docInScope e.doc.docId e.doc.ontology = true :=
    fun e he => (hspecLib e he).2
  have hclInit : ∀ p ∈ ([(none, rootDoc)] : List (Option IRI × SourceDocument)),
      ∀ imp ∈ p.2.imports, imp ∈ rootDoc.imports ∨
        ∃ q ∈ ([(none, rootDoc)] : List (Option IRI × SourceDocument)),
          docMatchesIRI q.1 q.2 imp = true := by
    intro p hp imp himp; simp only [List.mem_singleton] at hp; subst hp
    exact Or.inl himp
  obtain ⟨hndF, hpreF, hsrcF, hscF, hclF⟩ :=
    resolveLoop_inv rootDoc.imports [(none, rootDoc)] parsedLib loaded hloop
      hndInit hscInitL hscInitR hclInit
  have hrootEntry : (none, rootDoc) ∈ loaded := hpreF (none, rootDoc) (List.mem_cons_self ..)
  have hmapEq : (loaded.map Prod.snd).map (·.docId) = loaded.map (·.2.docId) := by
    simp [List.map_map, Function.comp_def]
  refine ⟨hroot, hrootEntry, List.mem_map.mpr ⟨(none, rootDoc), hrootEntry, rfl⟩,
    by simpa [ResolvedImportClosure.docs, hmapEq] using hndF, ?_, ?_, hclF⟩
  · intro d hd
    obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hd
    exact hscF p hpMem
  · intro p hp
    rcases hsrcF p hp with hpInit | ⟨e, heLib, rfl⟩
    · simp only [List.mem_singleton] at hpInit; exact Or.inl hpInit
    · obtain ⟨⟨k, hkGe, _, txt, htxtMem, htxtParse⟩, _⟩ := hspecLib e heLib
      exact Or.inr ⟨k, hkGe, e.key, txt, htxtMem, htxtParse, rfl⟩

/-- A path of import requests from the root through the supplied catalog.
Each edge records the IRI used to match the target. -/
inductive ImportReachable (root : SourceDocument) (catalog : List LibraryEntry) :
    (Option IRI × SourceDocument) → Prop where
  | rootEntry : ImportReachable root catalog (none, root)
  | importEntry {source : Option IRI × SourceDocument} {target : LibraryEntry} {iri : IRI} :
      ImportReachable root catalog source → iri ∈ source.2.imports →
      target ∈ catalog → docMatchesIRI (some target.key) target.doc iri = true →
      ImportReachable root catalog (some target.key, target.doc)

private theorem resolveLoop_reachable (root : SourceDocument) (catalog : List LibraryEntry)
    (queue : List IRI) (loaded : List (Option IRI × SourceDocument))
    (rem : List LibraryEntry) (result : List (Option IRI × SourceDocument))
    (hres : resolveLoop queue loaded rem = some result)
    (hloaded : ∀ entry ∈ loaded, ImportReachable root catalog entry)
    (hrem : ∀ e ∈ rem, e ∈ catalog)
    (hqueue : ∀ iri ∈ queue, ∃ entry ∈ loaded, iri ∈ entry.2.imports) :
    ∀ entry ∈ result, ImportReachable root catalog entry := by
  cases queue with
  | nil =>
    rw [resolveLoop] at hres
    cases hres
    exact hloaded
  | cons iri rest =>
    rw [resolveLoop] at hres
    split at hres
    · exact resolveLoop_reachable root catalog rest loaded rem result hres hloaded hrem
        (fun target htarget => hqueue target (List.mem_cons_of_mem _ htarget))
    · split at hres
      · cases hres
      · rename_i selected rem' hselected
        obtain ⟨hmatch, hmem, hsub, _, _⟩ := extractMatchingEntry_spec hselected
        let entry : Option IRI × SourceDocument := (some selected.key, selected.doc)
        obtain ⟨source, hsource, himport⟩ := hqueue iri (List.mem_cons_self ..)
        have hreach : ImportReachable root catalog entry :=
          .importEntry (hloaded source hsource) himport (hrem selected hmem) hmatch
        have hloaded' : ∀ e ∈ loaded ++ [entry], ImportReachable root catalog e := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · exact hloaded e he
          · obtain rfl := List.mem_singleton.mp he
            exact hreach
        have hqueue' : ∀ target ∈ rest ++ selected.doc.imports,
            ∃ e ∈ loaded ++ [entry], target ∈ e.2.imports := by
          intro target htarget
          rcases List.mem_append.mp htarget with ht | ht
          · obtain ⟨e, he, himp⟩ := hqueue target (List.mem_cons_of_mem _ ht)
            exact ⟨e, List.mem_append_left _ he, himp⟩
          · exact ⟨entry, List.mem_append_right _ (List.mem_singleton_self _), ht⟩
        exact resolveLoop_reachable root catalog (rest ++ selected.doc.imports) (loaded ++ [entry])
          rem' result hres hloaded' (fun e he => hrem e (hsub e he)) hqueue'
termination_by (rem.length, queue.length)

/-- Successful resolution adds only documents reachable through the parsed catalog. -/
theorem resolveSourceImports_reachable
    {rootOFN : String} {library : List (IRI × String)} {closure : ResolvedImportClosure}
    (h : resolveSourceImports rootOFN library = some closure) :
    ∃ catalog, parseLibrary 1 library = some catalog ∧
      ∀ entry ∈ closure.entries, ImportReachable closure.root catalog entry := by
  simp only [resolveSourceImports, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨root, _, catalog, hcatalog, entries, hloop, rfl⟩
  refine ⟨catalog, hcatalog, ?_⟩
  apply resolveLoop_reachable root catalog root.imports [(none, root)] catalog entries hloop
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    exact .rootEntry
  · exact fun _ he => he
  · intro iri hiri
    exact ⟨(none, root), List.mem_singleton_self _, hiri⟩

/-- Semantic correspondence from raw `.ofn` source text and resolved `owl:imports`
closure to the flattened typed `Ontology`, preserving W3C OWL 2 §5.6.2
document-scoped anonymous individuals via `WellFormed.scopedImports_models_iff`. -/
theorem resolveSourceImports_models_iff
    {rootOFN : String} {library : List (IRI × String)} {closure : ResolvedImportClosure}
    (h : resolveSourceImports rootOFN library = some closure)
    (i : Interpretation dm) :
    models i closure.flattened ↔ ∀ d ∈ closure.docs, models i d.ontology := by
  obtain ⟨_, _, _, hnd, hscope, _, _⟩ := resolveSourceImports_spec h
  let documents : List (String × Ontology) := closure.docs.map fun d => (d.docId, d.ontology)
  have hfst : documents.map Prod.fst = closure.docs.map (·.docId) := by
    simp [documents, List.map_map, Function.comp_def]
  have hsnd : documents.map Prod.snd = closure.docs.map (·.ontology) := by
    simp [documents, List.map_map, Function.comp_def]
  have hsc : ∀ p ∈ documents, docInScope p.1 p.2 = true := by
    intro p hp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    exact hscope d hd
  have hmain := scopedImports_models_iff i documents (hfst ▸ hnd) hsc
  rw [hsnd] at hmain
  rw [ResolvedImportClosure.flattened, hmain]
  constructor
  · intro hall d hd
    exact hall (d.docId, d.ontology) (List.mem_map.mpr ⟨d, hd, rfl⟩)
  · intro hall p hp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    exact hall d hd

theorem resolveSourceImports_sat_iff
    {rootOFN : String} {library : List (IRI × String)} {closure : ResolvedImportClosure}
    (h : resolveSourceImports rootOFN library = some closure) :
    Satisfiable dm closure.flattened ↔
      ∃ i : Interpretation dm, ∀ d ∈ closure.docs, models i d.ontology := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (resolveSourceImports_models_iff h i).mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (resolveSourceImports_models_iff h i).mpr hi⟩

/-! ### 6. End-to-End Source + Import-Closure Conformance Decision Adapters -/

private def decideParsedClosure? (decideOntology : Ontology → Option Bool) (rootOFN : String) (library : List (IRI × String)) :
    Option (ResolvedImportClosure × Bool) :=
  (resolveSourceImports rootOFN library).bind fun closure =>
    if ontologyXMLLiteralsValid true closure.flattened then
      (decideOntology closure.flattened).map fun b => (closure, b)
    else none

private theorem decideParsedClosure_iff
    {decideOntology : Ontology → Option Bool}
    (correct : ∀ {o b}, decideOntology o = some b → (b = true ↔ Satisfiable datatypeMap o))
    {rootOFN : String} {library : List (IRI × String)}
    {closure : ResolvedImportClosure} {b : Bool}
    (h : decideParsedClosure? decideOntology rootOFN library = some (closure, b)) :
    resolveSourceImports rootOFN library = some closure ∧
    ontologyXMLLiteralsValid true closure.flattened = true ∧
    (b = true ↔ ∃ i : Interpretation datatypeMap, ∀ d ∈ closure.docs, models i d.ontology) := by
  simp only [decideParsedClosure?, Option.bind_eq_some_iff] at h
  rcases h with ⟨cl, hcl, hrest⟩
  split at hrest
  · rename_i hxml
    simp only [Option.map_eq_some_iff] at hrest
    rcases hrest with ⟨b', hb', hpair⟩
    cases hpair
    exact ⟨hcl, hxml, (correct hb').trans (resolveSourceImports_sat_iff hcl)⟩
  · cases hrest

/-- Resolve the source import closure and decide it using the wider typed adapter,
which includes the universal object fragment. -/
def decideSourceClosure? (rootOFN : String) (library : List (IRI × String)) :
    Option (ResolvedImportClosure × Bool) :=
  decideParsedClosure? decideWithWiderDataRanges? rootOFN library

def decideObjectSourceClosure? := decideParsedClosure? ObjectRoleBounds.decideObjectHierarchy?

theorem decideObjectSourceClosure_iff {root library closure b}
    (h : decideObjectSourceClosure? root library = some (closure, b)) :
    resolveSourceImports root library = some closure ∧
    ontologyXMLLiteralsValid true closure.flattened = true ∧
    (b = true ↔ ∃ i : Interpretation datatypeMap, ∀ d ∈ closure.docs, models i d.ontology) :=
  decideParsedClosure_iff ObjectRoleBounds.decideObjectHierarchy_iff h

/-- The universal decision alone, for callers with an existing ranked path. -/
def decideUniversalSourceClosure? (rootOFN : String) (library : List (IRI × String)) :
    Option (ResolvedImportClosure × Bool) :=
  decideParsedClosure? OWLUniversal.decideUniversalOntology? rootOFN library

theorem decideSourceClosure_iff
    {rootOFN : String} {library : List (IRI × String)}
    {closure : ResolvedImportClosure} {b : Bool}
    (h : decideSourceClosure? rootOFN library = some (closure, b)) :
    resolveSourceImports rootOFN library = some closure ∧
    ontologyXMLLiteralsValid true closure.flattened = true ∧
    (b = true ↔ ∃ i : Interpretation datatypeMap, ∀ d ∈ closure.docs, models i d.ontology) :=
  decideParsedClosure_iff decideWithWiderDataRanges_iff h

theorem decideUniversalSourceClosure_iff
    {rootOFN : String} {library : List (IRI × String)}
    {closure : ResolvedImportClosure} {b : Bool}
    (h : decideUniversalSourceClosure? rootOFN library = some (closure, b)) :
    resolveSourceImports rootOFN library = some closure ∧
    ontologyXMLLiteralsValid true closure.flattened = true ∧
    (b = true ↔ ∃ i : Interpretation datatypeMap, ∀ d ∈ closure.docs, models i d.ontology) :=
  decideParsedClosure_iff OWLUniversal.decideUniversalOntology_iff h

/-- Parse a standalone subclass query with the root document's prefixes.
The query may declare additional prefixes. -/
def parseSourceSubclass (prefixes : PrefixMap) (input : String) : Option (ClassExpr × ClassExpr) := do
  let tokens ← tokenizeTotal input
  let (prefixes, rest) ← parsePrefixDeclsTotal (tokens.length + 1) prefixes tokens
  match parseAxiomTotal "query" prefixes (rest.length + 1) rest with
  | some (some (.subClassOf a b), []) => some (a, b)
  | _ => none

/-- Decide a supported subclass query against the full resolved import closure. -/
private def decideSourceSubclassUsing? (solve : Ontology → ClassExpr → ClassExpr → Option Sabrina.ALC.InclusionVerdict)
    (rootOFN query : String) (library : List (IRI × String)) :
    Option (ResolvedImportClosure × (ClassExpr × ClassExpr) × Sabrina.ALC.InclusionVerdict) :=
  (resolveSourceImports rootOFN library).bind fun closure =>
    if ontologyXMLLiteralsValid true closure.flattened then
      (parseSourceSubclass closure.root.prefixes query).bind fun (a, b) =>
        (solve closure.flattened a b).map fun v =>
          (closure, (a, b), v)
    else none

private theorem decideSourceSubclassUsing_sound
    {solve : Ontology → ClassExpr → ClassExpr → Option Sabrina.ALC.InclusionVerdict}
    (correct : ∀ {o a b v}, solve o a b = some v → Normalize.queryVerdictClaim o (.subClassOf a b) v)
    {rootOFN query : String} {library : List (IRI × String)}
    {closure : ResolvedImportClosure} {a b : ClassExpr} {v : Sabrina.ALC.InclusionVerdict}
    (h : decideSourceSubclassUsing? solve rootOFN query library = some (closure, (a, b), v)) :
    resolveSourceImports rootOFN library = some closure ∧
    ontologyXMLLiteralsValid true closure.flattened = true ∧
    parseSourceSubclass closure.root.prefixes query = some (a, b) ∧
    Normalize.queryVerdictClaim closure.flattened (.subClassOf a b) v := by
  simp only [decideSourceSubclassUsing?, Option.bind_eq_some_iff] at h
  obtain ⟨cl, hcl, h⟩ := h
  split at h
  · rename_i hxml
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨c, e⟩, hparse, verdict, hdec, hpair⟩ := h
    cases hpair
    exact ⟨hcl, hxml, hparse, correct hdec⟩
  · contradiction

def decideUniversalSourceSubclass? := decideSourceSubclassUsing? OWLUniversal.decideUniversalSubclass?

theorem decideUniversalSourceSubclass_sound {root query library closure a b v}
    (h : decideUniversalSourceSubclass? root query library = some (closure, (a, b), v)) :
    resolveSourceImports root library = some closure ∧
    ontologyXMLLiteralsValid true closure.flattened = true ∧
    parseSourceSubclass closure.root.prefixes query = some (a, b) ∧
    Normalize.queryVerdictClaim closure.flattened (.subClassOf a b) v :=
  decideSourceSubclassUsing_sound OWLUniversal.decideUniversalSubclass_sound h

def decideObjectSourceSubclass? := decideSourceSubclassUsing? OWLUniversal.decideObjectSubclass?

theorem decideObjectSourceSubclass_sound {root query library closure a b v}
    (h : decideObjectSourceSubclass? root query library = some (closure, (a, b), v)) :
    resolveSourceImports root library = some closure ∧
    ontologyXMLLiteralsValid true closure.flattened = true ∧
    parseSourceSubclass closure.root.prefixes query = some (a, b) ∧
    Normalize.queryVerdictClaim closure.flattened (.subClassOf a b) v :=
  decideSourceSubclassUsing_sound OWLUniversal.decideObjectSubclass_sound h

theorem decideSourceClosure_unsat_iff
    {rootOFN : String} {library : List (IRI × String)}
    {closure : ResolvedImportClosure} {b : Bool}
    (h : decideSourceClosure? rootOFN library = some (closure, b)) :
    b = false ↔ ¬ ∃ i : Interpretation datatypeMap, ∀ d ∈ closure.docs, models i d.ontology := by
  rw [← (decideSourceClosure_iff h).2.2]
  cases b <;> simp

/-- Stricter end-to-end conformance adapter additionally gating on
`WellFormed.checkWellFormedOntology` (reserved vocabulary, arities, literal/facet
validity, simple-role restriction, and regular role hierarchy). -/
def decideWellFormedSourceClosure? (rootOFN : String) (library : List (IRI × String)) :
    Option (ResolvedImportClosure × Bool) :=
  (resolveSourceImports rootOFN library).bind fun closure =>
    if checkWellFormedOntology closure.flattened && ontologyXMLLiteralsValid true closure.flattened then
      (decideWithWiderDataRanges? closure.flattened).map fun b => (closure, b)
    else none

theorem decideWellFormedSourceClosure_iff
    {rootOFN : String} {library : List (IRI × String)}
    {closure : ResolvedImportClosure} {b : Bool}
    (h : decideWellFormedSourceClosure? rootOFN library = some (closure, b)) :
    resolveSourceImports rootOFN library = some closure ∧
    WellFormedOntology closure.flattened ∧
    ontologyXMLLiteralsValid true closure.flattened = true ∧
    (b = true ↔ ∃ i : Interpretation datatypeMap, ∀ d ∈ closure.docs, models i d.ontology) := by
  simp only [decideWellFormedSourceClosure?, Option.bind_eq_some_iff] at h
  rcases h with ⟨cl, hcl, hrest⟩
  split at hrest
  · rename_i hgate
    obtain ⟨hwf, hxml⟩ := Bool.and_eq_true_iff.mp hgate
    simp only [Option.map_eq_some_iff] at hrest
    rcases hrest with ⟨b', hb', hpair⟩
    cases hpair
    exact ⟨hcl, (checkWellFormedOntology_iff _).mp hwf, hxml,
      (decideWithWiderDataRanges_iff hb').trans (resolveSourceImports_sat_iff hcl)⟩
  · cases hrest

/-- Resolve, check, and decide a source import closure in the admitted real fragment. -/
def decideRealSourceClosure? (rootOFN : String) (library : List (IRI × String)) :
    Option (ResolvedImportClosure × Bool) :=
  (resolveSourceImports rootOFN library).bind fun closure =>
    if checkWellFormedOntology closure.flattened && ontologyXMLLiteralsValid true closure.flattened then
      (decideRealOntology? closure.flattened).map fun b => (closure, b)
    else none

theorem decideRealSourceClosure_iff
    {rootOFN : String} {library : List (IRI × String)}
    {closure : ResolvedImportClosure} {b : Bool}
    (h : decideRealSourceClosure? rootOFN library = some (closure, b)) :
    resolveSourceImports rootOFN library = some closure ∧
    WellFormedOntology closure.flattened ∧
    ontologyXMLLiteralsValid true closure.flattened = true ∧
    (b = true ↔ ∃ i : Interpretation Datatypes.realDatatypeMap,
      ∀ d ∈ closure.docs, models i d.ontology) := by
  simp only [decideRealSourceClosure?, Option.bind_eq_some_iff] at h
  obtain ⟨cl, hcl, hanswer⟩ := h
  split at hanswer
  · rename_i hgate
    obtain ⟨hwf, hxml⟩ := Bool.and_eq_true_iff.mp hgate
    obtain ⟨b', hb', hpair⟩ := Option.map_eq_some_iff.mp hanswer
    cases hpair
    exact ⟨hcl, (checkWellFormedOntology_iff _).mp hwf, hxml,
      (decideRealOntology_iff hb').trans (resolveSourceImports_sat_iff hcl)⟩
  · contradiction

/-! ### 7. End-to-End Live `#guard` Regressions -/

private def exPrefix : String :=
  "Prefix(:=<http://example.org/>)\n" ++
  "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n" ++
  "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n" ++
  "Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n"

-- 1. Single-document wider decimal range + annotation/declaration skipping
private def docDecimalSat : String :=
  exPrefix ++
  "Ontology(<http://example.org/dec>\n" ++
  "  Declaration(Class(:Sensor))\n" ++
  "  AnnotationAssertion(<http://example.org/label> :Sensor \"Sensor\"@en)\n" ++
  "  SubClassOf(Annotation(<http://example.org/note> \"ok\") :Sensor\n" ++
  "    DataSomeValuesFrom(:temp DatatypeRestriction(xsd:decimal xsd:minExclusive \"0.0\"^^xsd:decimal xsd:maxExclusive \"1.0\"^^xsd:decimal)))\n" ++
  "  ClassAssertion(:Sensor :s1)\n" ++
  ")\n"

#guard (decideSourceClosure? docDecimalSat []).map Prod.snd == some true
#guard (decideWellFormedSourceClosure? docDecimalSat []).map Prod.snd == some true

-- 2. Same-document anonymous individual _:x collides (UNSAT)
private def docSameBnodeUnsat : String :=
  exPrefix ++
  "Ontology(<http://example.org/sameBnode>\n" ++
  "  ClassAssertion(:A _:x)\n" ++
  "  ClassAssertion(ObjectComplementOf(:A) _:x)\n" ++
  ")\n"

#guard (decideSourceClosure? docSameBnodeUnsat []).map Prod.snd == some false

-- A bare string is the OWL 2 shorthand for rdf:PlainLiteral with no language tag.
#guard (parseSourceDocument "doc:0"
    r#"Ontology(DataPropertyAssertion(<http://example.org/p> <http://example.org/a> "abc"))"#).map
    (·.ontology) ==
  some [.dataAssertion "http://example.org/p" (.named "http://example.org/a") ⟨"abc@", rdf "PlainLiteral"⟩]

-- 3. Cross-document anonymous individual _:x does NOT collide (SAT per W3C OWL 2 §5.6.2!)
private def docBnodeRoot : String :=
  exPrefix ++
  "Ontology(<http://example.org/rootBnode>\n" ++
  "  Import(<http://example.org/importedBnode>)\n" ++
  "  ClassAssertion(:A _:x)\n" ++
  ")\n"

private def docBnodeImp : String :=
  exPrefix ++
  "Ontology(<http://example.org/importedBnode>\n" ++
  "  ClassAssertion(ObjectComplementOf(:A) _:x)\n" ++
  ")\n"

#guard (decideSourceClosure? docBnodeRoot [("http://example.org/importedBnode", docBnodeImp)]).map Prod.snd == some true

-- 4. Diamond + cyclic imports matched by versionIRI and ontologyIRI
private def docCycleRoot : String :=
  exPrefix ++
  "Ontology(<http://example.org/cycRoot> <http://example.org/cycRoot/v1>\n" ++
  "  Import(<http://example.org/modA/v2>)\n" ++
  "  Import(<http://example.org/modB>)\n" ++
  "  ClassAssertion(:Root :a)\n" ++
  ")\n"

private def docModA : String :=
  exPrefix ++
  "Ontology(<http://example.org/modA> <http://example.org/modA/v2>\n" ++
  "  Import(<http://example.org/shared>)\n" ++
  "  Import(<http://example.org/cycRoot/v1>)\n" ++
  "  SubClassOf(:Root DataSomeValuesFrom(:score DatatypeRestriction(xsd:decimal xsd:minInclusive \"1.5\"^^xsd:decimal)))\n" ++
  ")\n"

private def docModB : String :=
  exPrefix ++
  "Ontology(<http://example.org/modB>\n" ++
  "  Import(<http://example.org/shared>)\n" ++
  "  SubClassOf(:Root DataAllValuesFrom(:score DatatypeRestriction(xsd:decimal xsd:maxExclusive \"1.5\"^^xsd:decimal)))\n" ++
  ")\n"

private def docShared : String :=
  exPrefix ++
  "Ontology(<http://example.org/shared>\n" ++
  "  FunctionalDataProperty(:score)\n" ++
  ")\n"

private def cycleLib : List (IRI × String) := [
  ("http://example.org/keyA", docModA),
  ("http://example.org/keyB", docModB),
  ("http://example.org/keyShared", docShared)
]

-- Conflict across cyclic diamond imports (score ≥ 1.5 ∧ score < 1.5) -> UNSAT
#guard (decideSourceClosure? docCycleRoot cycleLib).map Prod.snd == some false
-- Closure contains all 4 unique documents
#guard (resolveSourceImports docCycleRoot cycleLib).map (fun c => c.docs.length) == some 4

-- 5. Missing import rejected with none
#guard (decideSourceClosure? docCycleRoot [("http://example.org/keyA", docModA)]).isNone == true

-- 6. Cross-import HasKey + decimal interval + owl:topObjectProperty + canonical rdf:XMLLiteral
private def docFullRoot : String :=
  exPrefix ++
  "Ontology(<http://example.org/fullRoot>\n" ++
  "  Import(<http://example.org/fullBase>)\n" ++
  "  ClassAssertion(:Item :i1)\n" ++
  "  ClassAssertion(:Item :i2)\n" ++
  "  DifferentIndividuals(:i1 :i2)\n" ++
  "  DataPropertyAssertion(:code :i1 \"0.5\"^^xsd:decimal)\n" ++
  "  DataPropertyAssertion(:code :i2 \"0.50\"^^xsd:decimal)\n" ++
  "  DataPropertyAssertion(:xml :i1 \"<doc a=\\\"1\\\" b=\\\"2\\\"></doc>\"^^rdf:XMLLiteral)\n" ++
  ")\n"

private def docFullBase : String :=
  exPrefix ++
  "Ontology(<http://example.org/fullBase>\n" ++
  "  HasKey(:Item (owl:topObjectProperty) (:code))\n" ++
  ")\n"

-- "0.5" and "0.50" denote the same decimal + HasKey(Item, (topObjectProperty), (code)) forces i1 = i2 -> UNSAT
#guard (decideSourceClosure? docFullRoot [("http://example.org/fullBase", docFullBase)]).map Prod.snd == some false

-- 7. The stricter XML gate rejects non-canonical <doc/> in imported document
private def docBadXMLImp : String :=
  exPrefix ++
  "Ontology(<http://example.org/badXML>\n" ++
  "  DataPropertyAssertion(:xml :i1 \"<doc/>\"^^rdf:XMLLiteral)\n" ++
  ")\n"

private def docBadXMLRoot : String :=
  exPrefix ++
  "Ontology(<http://example.org/badXMLRoot>\n" ++
  "  Import(<http://example.org/badXML>)\n" ++
  ")\n"

#guard (decideSourceClosure? docBadXMLRoot [("http://example.org/badXML", docBadXMLImp)]).isNone == true

-- 8. Canonical OFN serializer round-trip check on an ontology with multiple constructors
private def sampleOnt : Ontology := [
  .subClassOf (.named "http://example.org/A")
    (.objectSome (.inverse "http://example.org/r")
      (.dataMin 2 "http://example.org/d"
        (.restriction (xsd "decimal") [⟨xsd "minExclusive", ⟨"0.5", xsd "decimal"⟩⟩]))),
  .hasKey (.named "http://example.org/A") [.named topObjectProperty] ["http://example.org/d"],
  .classAssertion (.named "http://example.org/A") (.anonymous "doc:0" "b1")
]

#guard (parseSourceDocument "doc:0"
  (renderCanonicalOFN sampleOnt (some "http://example.org/o") (some "http://example.org/o/v1")
    ["http://example.org/imp"])).map (fun d => (d.ontologyIRI, d.versionIRI, d.imports, d.ontology)) ==
  some (some "http://example.org/o", some "http://example.org/o/v1", ["http://example.org/imp"], sampleOnt)

-- Both source adapters keep unsupported input separate from contradictory ABoxes.
#guard (decideWellFormedSourceClosure? docSameBnodeUnsat []).map Prod.snd == some false
#guard (decideWellFormedSourceClosure? docBnodeRoot
    [("http://example.org/importedBnode", docBnodeImp)]).map Prod.snd == some true
#guard (decideWellFormedSourceClosure? docBnodeRoot []).isNone
#guard (decideWellFormedSourceClosure? docBadXMLRoot [("http://example.org/badXML", docBadXMLImp)]).isNone

private def nonSimpleCardinalityABox : String :=
  exPrefix ++ r#"Ontology(
    TransitiveObjectProperty(:r)
    ClassAssertion(ObjectMaxCardinality(1 :r) :a)
  )"#

#guard (decideSourceClosure? nonSimpleCardinalityABox []).isNone
#guard (decideWellFormedSourceClosure? nonSimpleCardinalityABox []).isNone
#guard (decideSourceClosure? (exPrefix ++ "Ontology(ClassAssertion(:A))") []).isNone

-- The inverse-square chain forces r(a,b) from r(b,a) and r(b,b).
private def converseChainCase (extra : String) : String :=
  exPrefix ++ r#"Ontology(
    SubObjectPropertyOf(ObjectPropertyChain(ObjectInverseOf(:r) ObjectInverseOf(:r)) :r)
    ObjectPropertyAssertion(:r :b :a)
    ObjectPropertyAssertion(:r :b :b)
    DifferentIndividuals(:a :b)
    "# ++ extra ++ ")"

#guard (decideUniversalSourceClosure? (converseChainCase "") []).map Prod.snd == some true
#guard (decideSourceClosure? (converseChainCase "") []).map Prod.snd == some true
#guard (decideSourceClosure?
  (converseChainCase "ClassAssertion(ObjectAllValuesFrom(:r owl:Nothing) :a)") []).map Prod.snd == some false
#guard (decideUniversalSourceClosure?
  (converseChainCase "ClassAssertion(ObjectSomeValuesFrom(:r owl:Thing) :a)") []).isNone
#guard (decideSourceClosure?
  (converseChainCase "ClassAssertion(ObjectSomeValuesFrom(:r owl:Thing) :a)") []).map Prod.snd == some true
#guard (decideWellFormedSourceClosure? (converseChainCase "") []).isNone

private def inverseHeadCase : String :=
  exPrefix ++ r#"Ontology(
    SubObjectPropertyOf(ObjectPropertyChain(:r :r) ObjectInverseOf(:r))
    ObjectPropertyAssertion(:r :b :a)
    ObjectPropertyAssertion(:r :b :b)
    NegativeObjectPropertyAssertion(ObjectInverseOf(:r) :b :a)
  )"#

#guard (decideUniversalSourceClosure? inverseHeadCase []).map Prod.snd == some false

private def converseImport : String :=
  exPrefix ++ r#"Ontology(<http://example.org/chains>
    SubObjectPropertyOf(ObjectPropertyChain(ObjectInverseOf(:r) ObjectInverseOf(:r)) :r)
    ClassAssertion(ObjectComplementOf(:C) _:x)
  )"#

private def unrankedScopedRoot (extra : String) : String :=
  exPrefix ++ r#"Ontology(
    Import(<http://example.org/chains>)
    ClassAssertion(:C _:x)
    "# ++ extra ++ ")"

private def converseCatalog : List (IRI × String) :=
  [("http://example.org/chains", converseImport)]

#guard (decideSourceClosure? (unrankedScopedRoot "") converseCatalog).map Prod.snd == some true
#guard (decideSourceClosure?
  (unrankedScopedRoot "ClassAssertion(ObjectComplementOf(:C) _:x)") converseCatalog).map Prod.snd == some false
#guard (decideSourceClosure? (unrankedScopedRoot "") []).isNone

private def subtypeLengthCase (count range : String) : String :=
  exPrefix ++ "Ontology(Declaration(DataProperty(:p)) Declaration(NamedIndividual(:a)) " ++
    "ClassAssertion(DataMinCardinality(" ++ count ++ " :p " ++ range ++ ") :a))"

private def bothSubtypeLengthSpellings (subtype facets count : String)
    (wrap : String → String) (expected : Bool) : Bool :=
  let direct := "DatatypeRestriction(xsd:" ++ subtype ++ " " ++ facets ++ ")"
  let rewritten := "DataIntersectionOf(xsd:" ++ subtype ++
    " DatatypeRestriction(xsd:string " ++ facets ++ "))"
  [direct, rewritten].all fun range =>
    (decideWellFormedSourceClosure? (subtypeLengthCase count (wrap range)) []).map Prod.snd ==
      some expected

-- All six string subtypes support direct length bounds through the strict source adapter.
#guard ["normalizedString", "token", "language", "NMTOKEN", "Name", "NCName"].all fun subtype =>
  bothSubtypeLengthSpellings subtype
    "xsd:minLength \"1\"^^xsd:integer xsd:maxLength \"2\"^^xsd:integer" "2" id true

-- The only one-character Name outside NCName is ":". It cannot fill two slots.
private def outsideNCName (range : String) : String :=
  "DataIntersectionOf(" ++ range ++ " DataComplementOf(xsd:NCName))"

#guard bothSubtypeLengthSpellings "Name" "xsd:length \"1\"^^xsd:integer" "1" outsideNCName true
#guard bothSubtypeLengthSpellings "Name" "xsd:length \"1\"^^xsd:integer" "2" outsideNCName false

-- A restriction nested inside a complement excludes the one-character candidate.
#guard bothSubtypeLengthSpellings "Name" "xsd:length \"1\"^^xsd:integer" "1" (fun range =>
  "DataIntersectionOf(DataOneOf(\":\"^^xsd:string) DataComplementOf(" ++ range ++ "))") false

private def namePatternRestriction (base pattern : String) (facets : String := "") : String :=
  "DatatypeRestriction(xsd:" ++ base ++ " xsd:pattern \"" ++ pattern ++ "\"^^xsd:string " ++ facets ++ ")"

private def decideStringRange (count range : String) : Option Bool :=
  (decideWellFormedSourceClosure? (subtypeLengthCase count range) []).map Prod.snd

private def namePatternOver (pattern values : String) : String :=
  "DataIntersectionOf(" ++ namePatternRestriction "string" pattern ++ " DataOneOf(" ++ values ++ "))"

-- Latin-1 and supplementary-plane starts count as distinct values.
#guard decideStringRange "2" (namePatternOver r"\\i" r#""é"^^xsd:NCName "𐐀"^^xsd:Name"#) == some true
#guard decideStringRange "3" (namePatternOver r"\\i" r#""é"^^xsd:NCName "𐐀"^^xsd:Name"#) == some false

-- U+00B7 is a continuation character. U+037E is in a gap in the XML tables.
#guard decideStringRange "1" (namePatternOver r"\\i" r#""·"^^xsd:string"#) == some false
#guard decideStringRange "1" (namePatternOver r"\\c" r#""·"^^xsd:string"#) == some true
#guard decideStringRange "1" (namePatternOver r"\\c" r#"";"^^xsd:string"#) == some false
#guard decideStringRange "1" (namePatternOver r"\\c+" r#""·é"^^xsd:string"#) == some true

-- An NCName constraint still excludes colons, and the pattern combines with length.
#guard decideStringRange "1" ("DataIntersectionOf(" ++ namePatternRestriction "NCName" r"\\i\\c*"
    r#"xsd:length "2"^^xsd:integer"# ++ r#" DataOneOf("é·"^^xsd:string))"#) == some true
#guard decideStringRange "1" ("DataIntersectionOf(" ++ namePatternRestriction "NCName" r"\\i\\c*"
    r#"xsd:length "2"^^xsd:integer"# ++ r#" DataOneOf(":é"^^xsd:string))"#) == some false

-- Among single-character ASCII NCNames, only "_" fails xsd:language.
-- The second witness therefore needs the Unicode character sampler.
#guard decideStringRange "2" ("DataIntersectionOf(" ++ namePatternRestriction "NCName" r"\\i" ++
    " DataComplementOf(xsd:language))") == some true
-- General XSD patterns are now admitted by the exact cyclic solver; malformed patterns return none.
#guard decideStringRange "1" (namePatternRestriction "string" "[a-z]+") == some true
#guard decideStringRange "1" (namePatternRestriction "string" "[a-z") == none

private def irrationalRange : String :=
  "DataIntersectionOf(owl:real DataComplementOf(owl:rational))"

private def boundedIrrationalRange (facets : String) : String :=
  "DataIntersectionOf(DatatypeRestriction(owl:real " ++ facets ++
    ") DataComplementOf(owl:rational))"

private def openRealUnit : String :=
  boundedIrrationalRange r#"xsd:minExclusive "0"^^xsd:integer xsd:maxExclusive "1"^^xsd:integer"#

-- Irrational values are usable in Boolean ranges without having literal spellings.
#guard decideStringRange "1" irrationalRange == some true
#guard decideStringRange "3" openRealUnit == some true
#guard decideStringRange "1" (boundedIrrationalRange
  r#"xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "1"^^xsd:integer"#) == some false
#guard decideStringRange "2" ("DataIntersectionOf(" ++ openRealUnit ++
  r#" DataComplementOf(DatatypeRestriction(owl:real xsd:minExclusive "0.5"^^xsd:decimal)))"#) ==
  some true
#guard decideStringRange "1" ("DataIntersectionOf(" ++ irrationalRange ++
  r#" DataOneOf("1/2"^^owl:rational "0.6"^^xsd:decimal))"#) == some false

private def realKeyCase (range : String) : String :=
  exPrefix ++ r#"Ontology(
    Declaration(Class(:A))
    Declaration(NamedIndividual(:a))
    Declaration(NamedIndividual(:b))
    Declaration(NamedIndividual(:owner))
    Declaration(ObjectProperty(:ownedBy))
    Declaration(DataProperty(:p))
    DifferentIndividuals(:a :b)
    ClassAssertion(:A :a)
    ClassAssertion(:A :b)
    ObjectPropertyAssertion(:ownedBy :a :owner)
    ObjectPropertyAssertion(:ownedBy :b :owner)
    HasKey(:A (:ownedBy) (:p))
    SubClassOf(:A DataSomeValuesFrom(:p "# ++ range ++ ")))"

-- Two distinct irrational values satisfy the mixed key. One rational value cannot.
#guard (decideWellFormedSourceClosure? (realKeyCase openRealUnit) []).map Prod.snd == some true
#guard (decideWellFormedSourceClosure? (realKeyCase
  r#"DatatypeRestriction(owl:real xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "1"^^xsd:integer)"#)
  []).map Prod.snd == some false

-- The cut-semantics entry point exercises the verified datatype reduction.
#guard (decideRealSourceClosure? (subtypeLengthCase "3" openRealUnit) []).map Prod.snd == some true
#guard (decideRealSourceClosure? (realKeyCase openRealUnit) []).map Prod.snd == some true
#guard (decideRealSourceClosure? (realKeyCase
  r#"DatatypeRestriction(owl:real xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "1"^^xsd:integer)"#)
  []).map Prod.snd == some false

private def realImport : String :=
  exPrefix ++ "Ontology(<http://example.org/real-ranges> Declaration(Datatype(:Irrational)) " ++
    "DatatypeDefinition(:Irrational " ++ irrationalRange ++ "))"

private def realImportRoot : String :=
  exPrefix ++ r#"Ontology(
    Import(<http://example.org/real-ranges>)
    Declaration(DataProperty(:p))
    Declaration(NamedIndividual(:a))
    ClassAssertion(DataMinCardinality(2 :p :Irrational) :a)
  )"#

#guard (decideRealSourceClosure? realImportRoot
  [("http://example.org/real-ranges", realImport)]).map Prod.snd == some true

private def decideOrderedRange (count range : String) : Option Bool :=
  (decideRealSourceClosure? (subtypeLengthCase count range) []).map Prod.snd

private def adjacentFloatRange : String :=
  r#"DatatypeRestriction(xsd:float xsd:minInclusive "1"^^xsd:float
    xsd:maxInclusive "1.00000011920928955078125"^^xsd:float)"#

private def adjacentDoubleRange : String :=
  r#"DatatypeRestriction(xsd:double xsd:minInclusive "1"^^xsd:double
    xsd:maxInclusive "1.0000000000000002220446049250313080847263336181640625"^^xsd:double)"#

#guard decideOrderedRange "2" adjacentFloatRange == some true
#guard decideOrderedRange "3" adjacentFloatRange == some false
#guard decideOrderedRange "2" adjacentDoubleRange == some true
#guard decideOrderedRange "3" adjacentDoubleRange == some false

private def signedZeroRange : String :=
  r#"DatatypeRestriction(xsd:float xsd:minInclusive "-0.0"^^xsd:float xsd:maxInclusive "0.0"^^xsd:float)"#

#guard decideOrderedRange "2" signedZeroRange == some true
#guard decideOrderedRange "3" signedZeroRange == some false

private def nanRange : String :=
  r#"DataIntersectionOf(xsd:double DataComplementOf(
    DatatypeRestriction(xsd:double xsd:maxInclusive "INF"^^xsd:double)))"#

#guard decideOrderedRange "1" nanRange == some true
#guard decideOrderedRange "2" nanRange == some false

private def localSingletonRange : String :=
  r#"DatatypeRestriction(xsd:dateTime xsd:minInclusive "2000-01-01T12:00:00"^^xsd:dateTime
    xsd:maxInclusive "2000-01-01T12:00:00"^^xsd:dateTime)"#

#guard decideOrderedRange "1" localSingletonRange == some true
#guard decideOrderedRange "2" localSingletonRange == some false

private def dateAtMixedBound (localSeconds : String) : String :=
  r#"DataIntersectionOf(
    DatatypeRestriction(xsd:dateTime xsd:minInclusive "2000-01-01T00:00:00Z"^^xsd:dateTime)
    DataOneOf("2000-01-01T14:00:"# ++ localSeconds ++ r#""^^xsd:dateTime))"#

#guard decideOrderedRange "1" (dateAtMixedBound "00") == some false
#guard decideOrderedRange "1" (dateAtMixedBound "00.0001") == some true

private def tinyLocalInterval : String :=
  r#"DatatypeRestriction(xsd:dateTime xsd:minExclusive "2000-01-01T12:00:00"^^xsd:dateTime
    xsd:maxExclusive "2000-01-01T12:00:00.0001"^^xsd:dateTime)"#

#guard decideOrderedRange "3" tinyLocalInterval == some true

private def sameZonedInstant : String :=
  r#"DatatypeRestriction(xsd:dateTimeStamp
    xsd:minInclusive "2000-01-01T12:00:00Z"^^xsd:dateTimeStamp
    xsd:maxInclusive "2000-01-01T13:00:00+01:00"^^xsd:dateTimeStamp)"#

-- Timezone offsets contribute distinct values even at the same ordered instant.
#guard decideOrderedRange "2" sameZonedInstant == some true

private def finitePatternRange : String :=
  r#"DataIntersectionOf(DataOneOf("ab"^^xsd:string "ac"^^xsd:string "za"^^xsd:string)
    DatatypeRestriction(xsd:string xsd:pattern "a[b-c]"^^xsd:string))"#

#guard decideOrderedRange "2" finitePatternRange == some true
#guard decideOrderedRange "3" finitePatternRange == some false

private def finiteLanguageRange : String :=
  r#"DataIntersectionOf(
    DatatypeRestriction(rdf:PlainLiteral xsd:length "3"^^xsd:integer rdf:langRange "EN"^^xsd:string)
    DataOneOf("cat@en-US"^^rdf:PlainLiteral "dog@en"^^rdf:PlainLiteral
      "perro@es"^^rdf:PlainLiteral "fish@en-GB"^^rdf:PlainLiteral))"#

#guard decideOrderedRange "2" finiteLanguageRange == some true
#guard decideOrderedRange "3" finiteLanguageRange == some false

private def finiteUnicodePatternRange : String :=
  r#"DataIntersectionOf(
    DataOneOf("é1"^^xsd:string "𐐀2"^^xsd:string "ab"^^xsd:string)
    DataComplementOf(DatatypeRestriction(xsd:string xsd:pattern "[a-z]+"^^xsd:string)))"#

#guard decideOrderedRange "2" finiteUnicodePatternRange == some true
#guard decideOrderedRange "3" finiteUnicodePatternRange == some false

-- Unbounded xsd:pattern, rdf:langRange, length, subtype, and Boolean combinations.
#guard decideOrderedRange "2" r#"DatatypeRestriction(xsd:string xsd:pattern "a|b"^^xsd:string)"# == some true
#guard decideOrderedRange "3" r#"DatatypeRestriction(xsd:string xsd:pattern "a|b"^^xsd:string)"# == some false

#guard decideOrderedRange "3"
  r#"DatatypeRestriction(xsd:string xsd:pattern "a*"^^xsd:string xsd:maxLength "2"^^xsd:integer)"# == some true
#guard decideOrderedRange "4"
  r#"DatatypeRestriction(xsd:string xsd:pattern "a*"^^xsd:string xsd:maxLength "2"^^xsd:integer)"# == some false

#guard decideOrderedRange "1"
  r#"DataIntersectionOf(
    DatatypeRestriction(xsd:string xsd:pattern "a.*"^^xsd:string)
    DatatypeRestriction(xsd:string xsd:pattern "b.*"^^xsd:string))"# == some false

-- Complement of patterns: {"a","b","c"} \ {"a","b"} has exactly 1 value.
#guard decideOrderedRange "1"
  r#"DataIntersectionOf(
    DatatypeRestriction(xsd:string xsd:pattern "a|b|c"^^xsd:string)
    DataComplementOf(DatatypeRestriction(xsd:string xsd:pattern "a|b"^^xsd:string)))"# == some true
#guard decideOrderedRange "2"
  r#"DataIntersectionOf(
    DatatypeRestriction(xsd:string xsd:pattern "a|b|c"^^xsd:string)
    DataComplementOf(DatatypeRestriction(xsd:string xsd:pattern "a|b"^^xsd:string)))"# == some false

-- String subtypes combined with general xsd:pattern.
#guard decideOrderedRange "1"
  r#"DataIntersectionOf(xsd:NCName DatatypeRestriction(xsd:string xsd:pattern "[0-9]+"^^xsd:string))"# == some false
#guard decideOrderedRange "1"
  r#"DatatypeRestriction(xsd:token xsd:pattern " a|a  b"^^xsd:string)"# == some false
#guard decideOrderedRange "1"
  r#"DatatypeRestriction(xsd:token xsd:pattern "a b|a  b"^^xsd:string)"# == some true
#guard decideOrderedRange "2"
  r#"DatatypeRestriction(xsd:token xsd:pattern "a b|a  b"^^xsd:string)"# == some false
#guard decideOrderedRange "2"
  r#"DatatypeRestriction(xsd:language xsd:pattern "[a-z]{2}-[A-Z]{2}"^^xsd:string)"# == some true
#guard decideOrderedRange "1"
  r#"DatatypeRestriction(xsd:language xsd:pattern "[0-9]+"^^xsd:string)"# == some false

-- rdf:langRange on rdf:PlainLiteral: subsumption, disjointness, complements, and length/pattern mixes.
#guard decideOrderedRange "1"
  r#"DataIntersectionOf(
    DatatypeRestriction(rdf:PlainLiteral rdf:langRange "en-US"^^xsd:string)
    DataComplementOf(DatatypeRestriction(rdf:PlainLiteral rdf:langRange "EN"^^xsd:string)))"# == some false
#guard decideOrderedRange "2"
  r#"DataIntersectionOf(
    DatatypeRestriction(rdf:PlainLiteral rdf:langRange "en"^^xsd:string)
    DataComplementOf(DatatypeRestriction(rdf:PlainLiteral rdf:langRange "en-US"^^xsd:string)))"# == some true
#guard decideOrderedRange "1"
  r#"DataIntersectionOf(
    DatatypeRestriction(rdf:PlainLiteral rdf:langRange "en"^^xsd:string)
    DatatypeRestriction(rdf:PlainLiteral rdf:langRange "fr"^^xsd:string))"# == some false
#guard decideOrderedRange "1"
  r#"DataIntersectionOf(
    DatatypeRestriction(rdf:PlainLiteral rdf:langRange "en"^^xsd:string)
    xsd:string)"# == some false
#guard decideOrderedRange "3"
  r#"DatatypeRestriction(rdf:PlainLiteral xsd:length "0"^^xsd:integer rdf:langRange "en"^^xsd:string)"# == some true
#guard decideOrderedRange "2"
  r#"DatatypeRestriction(rdf:PlainLiteral xsd:pattern "hi|ok"^^xsd:string rdf:langRange "en"^^xsd:string)"# == some true

-- xsd:anyURI with xsd:pattern and length facets.
#guard decideOrderedRange "2"
  r#"DatatypeRestriction(xsd:anyURI xsd:pattern "http://(a|b)"^^xsd:string)"# == some true
#guard decideOrderedRange "3"
  r#"DatatypeRestriction(xsd:anyURI xsd:pattern "http://(a|b)"^^xsd:string)"# == some false
#guard decideOrderedRange "2"
  r#"DatatypeRestriction(xsd:anyURI xsd:pattern "https://[a-z]+"^^xsd:string xsd:maxLength "10"^^xsd:integer)"# == some true

-- Mixed HasKey with xsd:pattern: singleton pattern forces a = b (UNSAT), two-value pattern is SAT.
#guard (decideRealSourceClosure? (realKeyCase
  r#"DatatypeRestriction(xsd:string xsd:pattern "only"^^xsd:string)"#) []).map Prod.snd == some false
#guard (decideRealSourceClosure? (realKeyCase
  r#"DatatypeRestriction(xsd:string xsd:pattern "one|two"^^xsd:string)"#) []).map Prod.snd == some true

#print axioms parseSourceDocument_inScope
#print axioms tokenizeTotal_printSrcTokens
#print axioms parseDocumentTokens_renderOntologyTokens
#print axioms parseSourceDocument_renderCanonicalOFN
#print axioms mkDocId_injective
#print axioms resolveSourceImports_spec
#print axioms resolveSourceImports_reachable
#print axioms resolveSourceImports_models_iff
#print axioms resolveSourceImports_sat_iff
#print axioms decideSourceClosure_iff
#print axioms decideUniversalSourceClosure_iff
#print axioms decideObjectSourceClosure_iff
#print axioms decideObjectSourceSubclass_sound
#print axioms decideUniversalSourceSubclass_sound
#print axioms decideSourceClosure_unsat_iff
#print axioms decideWellFormedSourceClosure_iff
#print axioms decideRealSourceClosure_iff


end Sabrina.OWL2.SROIQD.Termination.SourceImport
