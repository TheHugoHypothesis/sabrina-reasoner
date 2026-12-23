import Sabrina.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.ImportsAndDecide
import Proofs.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.RoundTrip

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.ImportsAndDecide`. -/

namespace Sabrina.OWL2.SROIQD.Termination.SourceImport

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.WellFormed
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.XMLLiteral

theorem mkDocId_injective {m n : Nat} (h : mkDocId m = mkDocId n) : m = n := by
  have hlist := congrArg String.toList h
  simp only [mkDocId, String.toList_append, String.toList_ofList] at hlist
  have hdig : natToChars m = natToChars n := List.append_cancel_left hlist
  have hdec := congrArg (fun cs => parseNatStr (String.ofList cs)) hdig
  simpa only [parseNatStr_natToChars, Option.some.injEq] using hdec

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

theorem decideObjectSourceClosure_iff {root library closure b}
    (h : decideObjectSourceClosure? root library = some (closure, b)) :
    resolveSourceImports root library = some closure ∧
    ontologyXMLLiteralsValid true closure.flattened = true ∧
    (b = true ↔ ∃ i : Interpretation datatypeMap, ∀ d ∈ closure.docs, models i d.ontology) :=
  decideParsedClosure_iff ObjectRoleBounds.decideObjectHierarchy_iff h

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

theorem decideUniversalSourceSubclass_sound {root query library closure a b v}
    (h : decideUniversalSourceSubclass? root query library = some (closure, (a, b), v)) :
    resolveSourceImports root library = some closure ∧
    ontologyXMLLiteralsValid true closure.flattened = true ∧
    parseSourceSubclass closure.root.prefixes query = some (a, b) ∧
    Normalize.queryVerdictClaim closure.flattened (.subClassOf a b) v :=
  decideSourceSubclassUsing_sound OWLUniversal.decideUniversalSubclass_sound h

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
