import SabrinaTests.SWRL.Base

/-! No types from an inexact grounding. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

#guard label (OFNQuery.runRealize (Json.arr #[toJson OFNQuery.realizeFormat, toJson "o",
  toJson undecidedDoc])).2 == ("UNKNOWN", some false)

-- The query `ClassAssertion(:Big :a)` itself searches for long; the rule that decides its answer:
-- what the grounding entails holds, what it does not entail is no answer
#guard match RDF.StreamingXML.resolveImportClosureAutoFast undecidedDoc [] false with
  | .ok c =>
    let answered := fun (consistent : Bool) (v : Sabrina.ALC.InclusionVerdict) =>
      match settleQuery .dlSafe consistent
          (⟨v, .no⟩ : QueryAnswer c (.classAssertion (.named (ex "Big")) (.named (ex "a")))) "" with
      | .answered _ _ => true
      | _ => false
    answered false .entailed && answered false .inconsistent && answered true .refuted &&
      !answered false .refuted && !answered true .independent
  | .error _ => false

end SabrinaTests.SWRL
