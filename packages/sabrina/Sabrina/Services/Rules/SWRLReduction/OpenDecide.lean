import Sabrina.Services.Rules.SWRLReduction.SymSearch
import Sabrina.Services.Rules.SWRLReduction.RuledForm

/-!
# Deciding an ontology with rules over open values

`openDecide` joins the two case searches: `openSearch` splits on the instances of the rules over
asserted values, `symDecide` gives names to the values nobody asserted. Datatype definitions are
unfolded first, in the ontology and the rules (`ruledForm`). Both answers are proved for the
official semantics.
-/

set_option autoImplicit false

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

/-- Steps of the plain search before the values that nobody asserted get names. Splitting on the
    instances of the rules is enough for most ontologies. -/
def plainSteps : Nat := 64

/-- Steps of the search over named values. Rules that keep generating values have no bound that
    decides them: they can encode a counter machine. -/
def namedSteps : Nat := 512

/-- Decide `o` with DL-safe `rules`: the case search over instances, for a few steps, then the one
    over named values, then the first one for all its `steps`. -/
def openDecideCore (o : Ontology) (N : List IRI) (rules : List SWRLRule) (steps : Nat := 4096)
    (maxBatch : Nat := 4096) : OpenResult :=
  if !(o.realFree && rulesRealSafeBuiltins rules) then .unknown
  else match openSearch (ontologyRanges o) o N rules maxBatch (min steps plainSteps) true [[]] with
    | .unknown => match symDecide o N rules (min steps namedSteps) maxBatch with
      | .unknown => openSearch (ontologyRanges o) o N rules maxBatch steps true [[]]
      | r => r
    | r => r

/-- Decide `o` with DL-safe `rules` by the case searches, on the form without datatype definitions
    (`ruledForm`). -/
def openDecide (o : Ontology) (N : List IRI) (rules : List SWRLRule) : OpenResult :=
  match ruledForm o rules with
  | some (o', rules') => openDecideCore o' N rules'
  | none => .unknown

/-- Decide `o` with DL-safe `rules` where rules may read data values that are not asserted: the
    case search, then the CEGAR check that encodes violated instances, on the form without datatype
    definitions. Without that form (`openForm`) the CEGAR check answers with no proof. -/
def decideOpenRules? (o : Ontology) (N : List IRI) (rules : List SWRLRule) :
    Except String (Option Bool × Option FastWitness) :=
  match ruledForm o rules with
  | none => decideWithSWRLDataCegar? o N rules
  | some (o', rules') =>
    match (if rules'.isEmpty then .unknown else openDecideCore o' N rules') with
    | .sat _ _ => .ok (some true, none)
    | .unsat => .ok (some false, none)
    | .unknown => decideWithSWRLDataCegar? o' N rules'

end Sabrina.OWL2.SWRL
