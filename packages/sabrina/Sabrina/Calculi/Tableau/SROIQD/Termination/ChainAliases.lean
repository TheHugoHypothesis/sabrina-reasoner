import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQDecidable
import Sabrina.Calculi.Tableau.SROIQD.Termination.HierarchyRank

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole RoleTheory roleClosure)
open Sabrina.OWL2.Datatypes (datatypeMap)

def replaceAlias (closed : RoleTheory) (head r : OrientedRole) : OrientedRole :=
  if closed.contains (r, head) && closed.contains (head, r) then head else r

def replaceChainAliases (closed : RoleTheory) (c : RoleChains.Chain) : RoleChains.Chain :=
  {c with body := c.body.map (replaceAlias closed (c.head, false))}

/-- Replace a chain letter with the head if the unary hierarchy entails
inclusions in both directions. Chain heads and lengths are preserved. -/
def Problem.lowerChainAliases (p : Problem) : Problem :=
  {p with chains := p.chains.map (replaceChainAliases (roleClosure p.rules))}

def objectView (i : Interpretation datatypeMap) : ALC.Interpretation :=
  ⟨i.Object, i.objectNonempty, i.classes, i.objectProperties⟩

namespace Termination.BlockedForest

open Sabrina.RoleChains (findRank)

/-- Opt-in decision adapter. Simplicity is checked on the original problem,
and the rank is checked on the equivalent problem with chain aliases lowered. -/
def decideAfterLoweringChainAliases? (o : Ontology) : Option Bool :=
  (Normalize.normalizeWithDefs o).bind fun (_, p) =>
    let q := p.lowerChainAliases
    (findRank q.rules q.chains).bind fun rank =>
      if p.root = .top ∧ p.checkSimple = true then
        if h : q.lowerBottom.isSROIQD rank = true then some (decideSROIQDBool h)
        else none
      else none

end Termination.BlockedForest
end Sabrina.OWL2.SROIQD
