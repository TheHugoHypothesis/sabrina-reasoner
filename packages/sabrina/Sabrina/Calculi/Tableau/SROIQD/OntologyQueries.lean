import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Calculi.Tableau.SROIQD.Search
import Sabrina.Calculi.Tableau.SROIQD.CoreCompleteness

/-! # Tableau decisions over source ontologies

    Composes the verified normalization (`normalizeWithDefs`) with the `SROIQ(D)` tableau:
    certified consistency (`checkOntologyConsistency_sound`), query and equivalence verdicts
    (`checkOntologyQuery_sound`, `checkOntologyEquivQuery_sound`), and refutation completeness
    for any normalized ontology (`ontology_unsat_iff_sroiqdRefutation`). -/

namespace Sabrina.OWL2.Normalize

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Datatypes (datatypeMap supportedDatatype)
open Sabrina.OWL2.DataRanges (lowerSmallRanges)
open Sabrina.ALC (OrientedRole InclusionVerdict)

/-- Combined verdict for binary `EquivalentClasses` queries (`[q1, q2]`). -/
def equivVerdict (e1 e2 : InclusionEvidence) : InclusionVerdict :=
  if e1.verdict == .inconsistent || e2.verdict == .inconsistent then .inconsistent
  else if e1.verdict == .entailed && e2.verdict == .entailed then .entailed
  else if e1.verdict == .refuted || e2.verdict == .refuted then .refuted
  else .independent

/-- Semantic claim for a binary `EquivalentClasses` query verdict. -/
def equivQueryVerdictClaim (o : Ontology) (qAx : Axiom) : InclusionVerdict → Prop
  | .entailed => Satisfiable datatypeMap o ∧ Entails datatypeMap o [qAx]
  | .refuted => Satisfiable datatypeMap o ∧ ¬ Satisfiable datatypeMap (qAx :: o)
  | .independent => ¬ Entails datatypeMap o [qAx]
  | .inconsistent => ¬ Satisfiable datatypeMap o

end Sabrina.OWL2.Normalize
