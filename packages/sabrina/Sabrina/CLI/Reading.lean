import Lean.Data.Json
import Sabrina.CLI.Claim
import Sabrina.Frontend.IO.FunctionalSyntax
import Sabrina.Frontend.Preprocess.InvalidRestrictions

/-!
# Documents with datatype restrictions that OWL 2 does not allow

Outside the strict profile a malformed `xsd:pattern`, or a bound the datatype does not take, does not make a document
unusable: the restriction is read as an unknown datatype (`InvalidRestrictions.read`). An answer about such a document
lists them under `warnings` and is not verified, because it is about the reading.
-/

namespace Sabrina.CLI

open Lean Sabrina.OWL2
open Sabrina.OWL2.InvalidRestrictions

/-- The facets of a document or a query that OWL 2 does not allow, with the datatypes they restrict. -/
abbrev Unread := List (IRI × Facet)

/-- `warnings` for an answer about a reading, and no verification. -/
def unreadFields (bad : Unread) : List (String × Json) :=
  if bad.isEmpty then [] else [("warnings", toJson (bad.eraseDups.map fun (t, f) => warning t f)), withdrawn]

private def isBad (d : DataRange) : Bool := !(invalid d).isEmpty

/-- The reading of a document, unless it already uses the names a reading gives. -/
def readDocument (strict : Bool) (c : FunctionalSyntax.ResolvedOFNClosure) :
    FunctionalSyntax.ResolvedOFNClosure × Unread :=
  if strict || !(c.ontology.any fun ax => (axiomRanges ax).any isBad) && !(c.rules.any fun r => (ruleRanges r).any isBad)
  then (c, [])
  else
    let ranges := c.ontology.flatMap axiomRanges ++ c.rules.flatMap ruleRanges
    if ranges.all avoids then
      ({ c with ontology := c.ontology.map (mapAxiom read), rules := c.rules.map (mapRule read) }, ranges.flatMap invalid)
    else (c, [])

/-- The reading of a query or an assertion. -/
def readAxiom (strict : Bool) (ax : Axiom) : Axiom × Unread :=
  let ranges := axiomRanges ax
  if !strict && ranges.any isBad && ranges.all avoids then (mapAxiom read ax, ranges.flatMap invalid) else (ax, [])

end Sabrina.CLI
