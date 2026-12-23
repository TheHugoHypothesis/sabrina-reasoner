import Sabrina.Calculi.Tableau.SROIQD.Termination.SourceImportConformance
import Sabrina.Semantics.OWL2.QueryEntailment

/-! Exact four-way query entailment (`ENTAILED`, `REFUTED`, `SENTENCE_INDEPENDENT`,
`INCONSISTENT_ONTOLOGY`) over the full wider datatype and built-in property
fragment, for both `datatypeMap` and Dedekind-cut `realDatatypeMap`.

Every supported OWL 2 DL query axiom without anonymous individuals (`SubClassOf`,
`EquivalentClasses`, `DisjointClasses`, `ClassAssertion`,
`(Negative)ObjectPropertyAssertion`, `(Negative)DataPropertyAssertion`,
`SameIndividual`, `DifferentIndividuals`) has an exact semantic negation axiom
using `owl:topObjectProperty` existential witnesses (requiring no fresh
individual names and preserving `HasKey` semantics identically). Four-way
classification then reduces directly to consistency calls on
`decideRealOntology?` / `decideWithWiderDataRanges?`. -/

namespace Sabrina.OWL2.SROIQD.Termination.ExactQuery

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.WellFormed
open Sabrina.ALC (InclusionVerdict)
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.XMLLiteral
open Sabrina.OWL2.SROIQD.Termination.SourceImport

/-! ### 5. Typed & resolved-source query adapters for `realDatatypeMap` and `datatypeMap` -/

def decideRealQuery? (o : Ontology) (qAx : Axiom) : Option InclusionVerdict :=
  classifyQueryWith decideRealOntology? o qAx

def decideWiderQuery? (o : Ontology) (qAx : Axiom) : Option InclusionVerdict :=
  classifyQueryWith decideWithWiderDataRanges? o qAx

/-- Total verified parser for any standalone query axiom using the root
document's prefixes (and optional additional prefix declarations). -/
def parseSourceQuery (prefixes : PrefixMap) (input : String) : Option Axiom := do
  let tokens ← tokenizeTotal input
  let (prefixes, rest) ← parsePrefixDeclsTotal (tokens.length + 1) prefixes tokens
  match parseAxiomTotal "query" prefixes (rest.length + 1) rest with
  | some (some ax, []) => some ax
  | _ => none

/-- Decide any supported query axiom over a resolved finite `.ofn` import
closure under the Dedekind-cut `realDatatypeMap` semantics. -/
def decideRealSourceQuery? (rootOFN query : String) (library : List (IRI × String)) :
    Option (ResolvedImportClosure × Axiom × InclusionVerdict) :=
  (resolveSourceImports rootOFN library).bind fun closure =>
    (parseSourceQuery closure.root.prefixes query).bind fun qAx =>
      if checkWellFormedOntology closure.flattened &&
         checkWellFormedOntology (qAx :: closure.flattened) &&
         ontologyXMLLiteralsValid true (qAx :: closure.flattened) then
        (decideRealQuery? closure.flattened qAx).map fun v => (closure, qAx, v)
      else none

/-- Decide any supported query axiom over a resolved finite `.ofn` import
closure under the standard `datatypeMap` semantics. -/
def decideWiderSourceQuery? (rootOFN query : String) (library : List (IRI × String)) :
    Option (ResolvedImportClosure × Axiom × InclusionVerdict) :=
  (resolveSourceImports rootOFN library).bind fun closure =>
    (parseSourceQuery closure.root.prefixes query).bind fun qAx =>
      if checkWellFormedOntology closure.flattened &&
         checkWellFormedOntology (qAx :: closure.flattened) &&
         ontologyXMLLiteralsValid true (qAx :: closure.flattened) then
        (decideWiderQuery? closure.flattened qAx).map fun v => (closure, qAx, v)
      else none

end Sabrina.OWL2.SROIQD.Termination.ExactQuery
