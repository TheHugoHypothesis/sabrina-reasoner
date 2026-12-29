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

/-- The original axioms and rules before `InvalidRestrictions.read` rewrote any invalid restriction,
    used when rendering justifications so internal `urn:sabrina:unknown-restriction:` URIs never
    leak into `--explain` output. Empty for valid documents. -/
structure Originals where
  axioms : List (Axiom × Axiom) := []
  rules : List (SWRL.SWRLRule × SWRL.SWRLRule) := []

def Originals.axiomOf (orig : Originals) (ax : Axiom) : Axiom :=
  if orig.axioms.isEmpty then ax
  else (orig.axioms.find? (·.1 == ax)).map Prod.snd |>.getD ax

def Originals.ruleOf (orig : Originals) (r : SWRL.SWRLRule) : SWRL.SWRLRule :=
  if orig.rules.isEmpty then r
  else (orig.rules.find? (·.1 == r)).map Prod.snd |>.getD r

def Originals.addAxiom (orig : Originals) (rewritten original : Axiom) : Originals :=
  if rewritten == original then orig else { orig with axioms := (rewritten, original) :: orig.axioms }

/-- `warnings` for an answer about a reading, and no verification. -/
def unreadFields (bad : Unread) : List (String × Json) :=
  if bad.isEmpty then []
  else [("warnings", toJson (bad.eraseDups.map fun (t, f) => warning t f)), withdrawn, textWithdrawn]

def isBad (d : DataRange) : Bool := !(invalid d).isEmpty

/-- The reading of a document, together with a map back to the original axioms and rules for
    displaying justifications. -/
def readDocumentWithOriginals (strict : Bool) (c : FunctionalSyntax.ResolvedOFNClosure) :
    FunctionalSyntax.ResolvedOFNClosure × Unread × Originals :=
  if strict || !(c.ontology.any fun ax => (axiomRanges ax).any isBad) && !(c.rules.any fun r => (ruleRanges r).any isBad)
  then (c, [], {})
  else
    let ranges := c.ontology.flatMap axiomRanges ++ c.rules.flatMap ruleRanges
    if ranges.all avoids then
      let axPairs := c.ontology.map fun ax => (mapAxiom read ax, ax)
      let rulePairs := c.rules.map fun r => (mapRule read r, r)
      let orig : Originals := {
        axioms := axPairs.filter fun (a', a) => a' != a
        rules := rulePairs.filter fun (r', r) => r' != r }
      ({ c with ontology := axPairs.map Prod.fst, rules := rulePairs.map Prod.fst },
        ranges.flatMap invalid, orig)
    else (c, [], {})

/-- The reading of a document, unless it already uses the names a reading gives. -/
def readDocument (strict : Bool) (c : FunctionalSyntax.ResolvedOFNClosure) :
    FunctionalSyntax.ResolvedOFNClosure × Unread :=
  let (c', bad, _) := readDocumentWithOriginals strict c
  (c', bad)

/-- The reading of a query or an assertion. -/
def readAxiom (strict : Bool) (ax : Axiom) : Axiom × Unread :=
  let ranges := axiomRanges ax
  if !strict && ranges.any isBad && ranges.all avoids then (mapAxiom read ax, ranges.flatMap invalid) else (ax, [])

end Sabrina.CLI
