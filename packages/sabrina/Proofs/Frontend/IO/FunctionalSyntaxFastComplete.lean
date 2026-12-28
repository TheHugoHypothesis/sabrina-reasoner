/-
Copyright (c) 2026 SABRINA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Proofs.Frontend.IO.FunctionalSyntaxFastSplit
import Proofs.Frontend.IO.FunctionalSyntaxComplete

/-! # End-to-End Equivalence and Specification Proofs for `FunctionalSyntaxFast`

Combines the scanner, cache, sequential, and parallel chunk-splitting proofs for
`Sabrina.OWL2.FunctionalSyntaxFast` with the reference parser's soundness and completeness proofs
(`Proofs.Frontend.IO.FunctionalSyntaxComplete`) to establish, with no extra hypotheses and for
every input string and worker count:

* `parseDocumentWithId_ok_iff`:
  `FunctionalSyntaxFast.parseDocumentWithId docId s workers = .ok doc ↔`
  `FunctionalSyntax.parseDocumentWithId docId s = .ok doc`
* `parseDocumentWithId_sound`:
  `FunctionalSyntaxFast.parseDocumentWithId docId s workers = .ok doc → Reads docId s doc`
* `parseDocumentWithId_complete_or_budget`:
  `Reads docId s doc →`
  `FunctionalSyntaxFast.parseDocumentWithId docId s workers = .ok doc ∨`
  `FunctionalSyntaxFast.parseDocumentWithId docId s workers = .error iriExpansionError`
* `parseDocumentWithId_of_Denotes_or_budget`:
  `Denotes docId s doc →`
  `FunctionalSyntaxFast.parseDocumentWithId docId s workers = .ok doc ∨`
  `FunctionalSyntaxFast.parseDocumentWithId docId s workers = .error iriExpansionError`

Error texts and byte/token positions on rejected inputs may differ between the fast and reference
parsers; `iriExpansionError` on tokenizable inputs matches exactly.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/

namespace Sabrina.OWL2.FunctionalSyntaxFast

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax (ParsedDocument iriExpansionError)
open Sabrina.OWL2.FunctionalSyntaxSpec (Reads Denotes)

/-- **Main Fast-Parser Equivalence (no extra hypotheses)**: for every document identifier, input
    string, worker count, and parsed document, `FunctionalSyntaxFast.parseDocumentWithId` accepts
    `doc` if and only if the proved reference parser `FunctionalSyntax.parseDocumentWithId` accepts
    the exact same `doc`. -/
theorem parseDocumentWithId_ok_iff
    (docId s : String) (workers : Nat) (doc : ParsedDocument) :
    FunctionalSyntaxFast.parseDocumentWithId docId s workers = .ok doc ↔
    FunctionalSyntax.parseDocumentWithId docId s = .ok doc :=
  Proofs.parseDocumentWithIdWith_ok_iff docId s workers parallelMinBytes (512 * 1024) doc

/-- **Soundness of `FunctionalSyntaxFast.parseDocumentWithId`**: for every worker count, any
    document accepted by the fast parser satisfies the independent reader specification `Reads`. -/
theorem parseDocumentWithId_sound
    (docId s : String) (workers : Nat) (doc : ParsedDocument)
    (h : FunctionalSyntaxFast.parseDocumentWithId docId s workers = .ok doc) :
    Reads docId s doc :=
  FunctionalSyntaxComplete.parseDocumentWithId_sound
    ((parseDocumentWithId_ok_iff docId s workers doc).mp h)

/-- **Completeness of `FunctionalSyntaxFast.parseDocumentWithId` (up to `iriExpansionBudget`)**:
    for every worker count, every document satisfying `Reads` is either parsed into the exact same
    `ParsedDocument` or rejected with `iriExpansionError`. -/
theorem parseDocumentWithId_complete_or_budget
    (docId s : String) (workers : Nat) (doc : ParsedDocument)
    (h : Reads docId s doc) :
    FunctionalSyntaxFast.parseDocumentWithId docId s workers = .ok doc ∨
    FunctionalSyntaxFast.parseDocumentWithId docId s workers = .error iriExpansionError := by
  have ⟨ts, hlex, _⟩ := h
  have htok : FunctionalSyntax.tokenize s = .ok (ts.map FunctionalSyntaxComplete.ofTerminal) :=
    FunctionalSyntaxComplete.tokenize_complete hlex
  rcases FunctionalSyntaxComplete.parseDocumentWithId_complete_or_budget h with hok | herr
  · exact Or.inl ((parseDocumentWithId_ok_iff docId s workers doc).mpr hok)
  · exact Or.inr (Proofs.parseDocumentWithIdWith_budget_err docId s workers
      parallelMinBytes (512 * 1024) _ htok herr)

/-- **W3C Completeness Corollary for `FunctionalSyntaxFast.parseDocumentWithId`**: for every
    worker count, every document valid under the strict W3C 2012 specification `Denotes` is either
    parsed into the exact same `ParsedDocument` or rejected with `iriExpansionError`. -/
theorem parseDocumentWithId_of_Denotes_or_budget
    (docId s : String) (workers : Nat) (doc : ParsedDocument)
    (h : Denotes docId s doc) :
    FunctionalSyntaxFast.parseDocumentWithId docId s workers = .ok doc ∨
    FunctionalSyntaxFast.parseDocumentWithId docId s workers = .error iriExpansionError :=
  parseDocumentWithId_complete_or_budget docId s workers doc
    (FunctionalSyntaxSpec.Denotes_imp_Reads h)

/-- Exact equivalence for the default-id entry point `FunctionalSyntaxFast.parseDocument`. -/
theorem parseDocument_ok_iff (s : String) (doc : ParsedDocument) :
    FunctionalSyntaxFast.parseDocument s = .ok doc ↔
    FunctionalSyntax.parseDocument s = .ok doc :=
  parseDocumentWithId_ok_iff "doc:0" s 4 doc

end Sabrina.OWL2.FunctionalSyntaxFast
