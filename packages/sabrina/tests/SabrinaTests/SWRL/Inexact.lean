import SabrinaTests.SWRL.Base

/-! No negative answer from an inexact grounding. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

/-! ### No negative answer from an inexact grounding

No integer has the square 2, but the search only knows linear consequences of a product: it must not
answer, and neither may the grounding, which knows no value of `:p`. -/

private def ask (query : List String) : String × Option Bool :=
  label (OFNQuery.run (Json.arr (#[toJson OFNQuery.requestFormat, toJson "o", toJson undecidedDoc] ++
    (query.map toJson).toArray))).2

#guard ask [] == ("UNKNOWN", some false)

end SabrinaTests.SWRL
