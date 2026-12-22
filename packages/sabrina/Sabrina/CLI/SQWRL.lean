import Lean.Data.Json
import Sabrina.CLI.Response
import Sabrina.Frontend.IO.FunctionalSyntax

/-!
# SQWRL queries

SQWRL (O'Connor & Das, OWLED 2009) reuses SWRL syntax as a query language for
Protégé's SWRLTab. Its operators (`sqwrl:select`, `sqwrl:count`, `sqwrl:orderBy`, ...)
are output and aggregation directives with no truth condition under the OWL 2 Direct
Semantics, and SWRLTab does not fire SQWRL queries as rules. A rule that mentions any
`sqwrl:` built-in is therefore a query, not an axiom: the CLI leaves it out of
reasoning and reports how many it dropped in `ignored_sqwrl_queries`.

This is input selection in the CLI layer. Answers are certified for the ontology and
the remaining rules, exactly as if the queries were absent from the document.
-/

namespace Sabrina.CLI

open Lean Sabrina.OWL2

/-- Namespace of every SQWRL built-in library version (`.../built-ins/3.4/sqwrl.owl#...`). -/
def sqwrlNamespace : String := "http://sqwrl.stanford.edu/"

def isSQWRLAtom : SWRL.SWRLAtom → Bool
  | .builtinAtom b _ => b.startsWith sqwrlNamespace
  | _ => false

/-- A rule is a SQWRL query when any body or head atom is a SQWRL built-in. -/
def isSQWRLQuery (r : SWRL.SWRLRule) : Bool :=
  r.body.any isSQWRLAtom || r.head.any isSQWRLAtom

/-- Remove SQWRL queries from the closure's rules; return the count removed. -/
def dropSQWRLQueries (c : FunctionalSyntax.ResolvedOFNClosure) :
    FunctionalSyntax.ResolvedOFNClosure × Nat :=
  let (queries, rules) := c.rules.partition isSQWRLQuery
  ({ c with rules := rules }, queries.length)

/-- Append `ignored_sqwrl_queries` to response fields when any query was dropped. -/
def withIgnoredSQWRL (n : Nat) (fields : List (String × Json)) : List (String × Json) :=
  if n == 0 then fields else fields ++ [("ignored_sqwrl_queries", toJson n)]

/-- `answer` that also reports dropped SQWRL queries. -/
def answerSQWRL (n : Nat) (cl : Claim) (p : Proved cl.Holds) (fields : List (String × Json)) : Json :=
  answer cl p (withIgnoredSQWRL n fields)

/-- `decline` that also reports dropped SQWRL queries. -/
def declineSQWRL (n : Nat) (reason : String) (fields : List (String × Json)) : Json :=
  decline reason (withIgnoredSQWRL n fields)

end Sabrina.CLI
