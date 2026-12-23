import Sabrina.Calculi.Tableau.GradedBridge
import Sabrina.Logics.RoleChains.RankedSearch

/-! Relate the complete noncounting search to the shared model theory via
the graded embedding. -/

namespace Sabrina.OWL2.RankedBridge

open Sabrina.RoleChains (Chain Ranked Rank)
open Sabrina.ALC (RoleTheory)

def gradedConcept : Sabrina.ALC.Concept → Sabrina.Graded.Concept
  | .top => .top
  | .atom name => .atom name
  | .neg c => (gradedConcept c).dual
  | .conj a b => .conj (gradedConcept a) (gradedConcept b)
  | .some r c => .some r (gradedConcept c)

def gradedInclusion (q : Sabrina.ALC.Inclusion) : Sabrina.Graded.Inclusion :=
  ⟨gradedConcept q.sub,gradedConcept q.sup⟩

def ontology (rules : RoleTheory) (chains : List Chain) (tbox : Sabrina.ALC.TBox) : Ontology :=
  GradedBridge.ontology rules chains (tbox.map gradedInclusion)

def conceptSat (d : DatatypeMap) (rules : RoleTheory) (chains : List Chain)
    (tbox : Sabrina.ALC.TBox) (root : Sabrina.ALC.Concept) : Prop :=
  ∃ i : Interpretation d, models i (ontology rules chains tbox) ∧
    ∃ x, classHolds i x (GradedBridge.concept (gradedConcept root))

end Sabrina.OWL2.RankedBridge
