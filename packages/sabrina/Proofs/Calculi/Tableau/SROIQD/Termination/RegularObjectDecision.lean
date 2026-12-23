import Sabrina.Calculi.Tableau.SROIQD.Termination.RegularObjectDecision
import Proofs.Calculi.Tableau.SROIQD.Termination.WeakRegularity
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQDecidable

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.RegularObjectDecision`. -/

namespace Sabrina.OWL2.RoleHierarchy.Stefanoni

open Sabrina.RoleChains (findRank Rank checkRegular)
open SROIQD SROIQD.Termination.BlockedForest

theorem decideRegularObject_iff {p : Problem} (h : RegularObjectInput p) :
    decideRegularObject p h = true ↔ p.Sat :=
  decideSROIQBool_iff (checked h)

theorem decideRegularObject_ontology_iff {p : Problem} {o : Ontology} {defs}
    (hnorm : Normalize.normalizeWithDefs o = some (defs,p)) (hroot : p.root = .top)
    (h : RegularObjectInput p) :
    decideRegularObject p h = true ↔ Satisfiable Datatypes.datatypeMap o :=
  decideSROIQBool_ontology_iff (checked h) hnorm hroot

#print axioms decideRegularObject_iff

#print axioms decideRegularObject_ontology_iff

end Sabrina.OWL2.RoleHierarchy.Stefanoni
