import Sabrina.Calculi.Tableau.SROIQD.Search
import Lean.Data.Json

/-! What several commands share: how a data value is written as JSON, and the check of the role
    restrictions. -/

namespace Sabrina.CLI.Common

open Lean
open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.ALC

def encodeFloatVal : FloatVal → Json
  | .negInf => toJson "-INF"
  | .posInf => toJson "INF"
  | .nan => toJson "NaN"
  | .negZero => toJson "-0.0"
  | .posZero => toJson "0.0"
  | .finite q => toJson s!"{q.num}/{q.den}"

def encodeValue : Value → Json
  | .boolean b => toJson [toJson "boolean", toJson b]
  | .number q => toJson [toJson "number", toJson s!"{q.num}/{q.den}"]
  | .irrational q => toJson [toJson "irrational-witness", toJson s!"{q.num}/{q.den}"]
  | .float fv => toJson [toJson "float", encodeFloatVal fv]
  | .double fv => toJson [toJson "double", encodeFloatVal fv]
  | .plainLiteral s "" => toJson [toJson "string", toJson s]
  | .plainLiteral s lang => toJson [toJson "plain-literal", toJson s, toJson lang]
  | .anyURI s => toJson [toJson "anyURI", toJson s]
  | .hexBinary bs => toJson [toJson "hexBinary", toJson (bs.map fun b => toJson b.toNat)]
  | .base64Binary bs => toJson [toJson "base64Binary", toJson (bs.map fun b => toJson b.toNat)]
  | .dateTime dt => toJson [toJson "dateTime", toJson s!"{dt.epochSeconds.num}/{dt.epochSeconds.den}", toJson dt.hasTimezone, toJson dt.timezoneOffset]
  | .xmlLiteral s => toJson [toJson "xmlLiteral", toJson s]

def checkRoleRestrictions (p : Problem) : Option String := Id.run do
  let closed := roleClosure p.rules
  for r in p.simpleRoles do
    if let some src := RoleChains.SimpleRoles.firstComposite closed p.chains r then
      let orient := if src.2 then "inverse of " else ""
      return some s!"non-simple role {r.1} used where a simple role is required; composite subrole: {orient}{src.1}"
  if !RoleChains.checkInferredRank p.rules p.chains then
    return some "no validated rank for this role hierarchy"
  return none

end Sabrina.CLI.Common
