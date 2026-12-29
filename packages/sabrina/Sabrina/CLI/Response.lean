import Lean.Data.Json
import Sabrina.CLI.Claim

/-!
# The JSON envelope

Every response is either an *answer*, printed from a claim with its proof status, or *declined*
(`UNKNOWN`, `UNSUPPORTED`, `REJECTED`), which is never verified.
-/

namespace Sabrina.CLI

open Lean

/-- Response key: the answer is exact under the official semantics, `realDatatypeMap` (the OWL 2
    datatype map) with the built-ins `realBuiltinSem`. Every claim is stated for those semantics,
    so an answer has it exactly when it is proved. -/
def realSemanticsKey : String := "real_semantics_certified"

/-- Response key: the answer does not depend on grounding rules only on candidate literals, which
    is complete only when `SWRL.concreteGroundingExact` holds. A proved answer never does. -/
def dataClosedKey : String := "swrl_grounding_exact"

/-- The fields of an answer beside its verdict: they can withdraw verification but not grant it,
    and the two semantics keys follow the proof. -/
def answerFields (verified : Bool) (fields : List (String × Json)) : List (String × Json) :=
  (onlyWithdraw fields).map fun (k, v) =>
    if k == realSemanticsKey then (k, toJson verified)
    else if k == dataClosedKey && verified then (k, toJson true)
    else (k, v)

/-- An answer: the verdict and `lean_verified` come from the claim and its proof. -/
def answer (cl : Claim) (p : Proved cl.Holds) (fields : List (String × Json)) : Json :=
  Json.mkObj (("format", toJson "sabrina-result-v1") :: verdictFields cl p ++
    answerFields p.verified fields)

/-- A response that answers nothing. -/
def decline (reason : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("format", toJson "sabrina-result-v1") :: declinedFields reason ++
    fields.filter fun (k, _) => k != "verdict" && k != "lean_verified" && k != "text_verified")

/-- Whether `resp` is an `UNKNOWN` response. -/
def isUnknown (resp : Json) : Bool :=
  (resp.getObjValAs? String "verdict").toOption == some "UNKNOWN"

end Sabrina.CLI
