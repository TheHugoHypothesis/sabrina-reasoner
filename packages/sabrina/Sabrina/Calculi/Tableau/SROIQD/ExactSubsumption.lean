import Sabrina.Calculi.Tableau.SROIQD.OntologyQueries
import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction
import Sabrina.Semantics.OWL2.ClassHierarchy
import Sabrina.Calculi.Tableau.SROIQD.Termination.ForestFold
import Sabrina.Frontend.Preprocess.RoleAbsorption

/-! # Exact subsumption with countermodels

`exactSub? o a b` decides `o ⊨ a ⊑ b` for named classes. It first runs the bounded tableau on
the counter-problem `a ⊓ ¬b` and keeps its evidence only when `checkEvidence` accepts it; a
refutation proves the subsumption, a model refutes it and is returned. When the bounded search
gives no checked evidence, the exact SROIQ decision runs on the role-absorbed counter-problem
(absorption fires `D ⊓ ∃R.F ⊑ X` only where `F` holds), and outside its fragment the exact
decision with wider datatypes (`decideWithWiderDataRanges?`) decides.

A returned countermodel refutes more than the query: every pair `(c, d)` separated at one of its
worlds is a non-subsumption of `o` (`exactSub_harvest`). Classifiers use this to settle many
candidates per tableau run. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.OWL2
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.OWL2.Classification (decidesSubsumption)

/-- Bounded tableau on the counter-problem of `a ⊑ b`, with checked evidence. -/
def counterEvidence? (o : Ontology) (a b : IRI) : Option (Bool × Option SROIQDModel) :=
  match normalizeWithDefs o with
  | none => none
  | some (defs, p) =>
    match queryToInclusions defs (.subClassOf (.named a) (.named b)) with
    | some [q] =>
      let cnt := counterProblem p q
      if q.sub.hasNoAnon && q.sup.hasNoAnon && cnt.checkSimple then
        let limits := Limits.forProblem cnt
        match propose cnt limits with
        | some ev =>
          if checkEvidence cnt limits.worlds ev then
            match ev with
            | .model m => some (false, some m)
            | .refutation _ _ => some (true, none)
          else none
        | none => none
      else none
    | _ => none

/-- Exact SROIQ decision on the counter-problem of the role-absorbed ontology. -/
def absorbedExact? (o : Ontology) (a b : IRI) : Option Bool :=
  if RoleAbsorption.usesAbsorbPrefix a || RoleAbsorption.usesAbsorbPrefix b then none
  else
    match normalizeWithDefs (RoleAbsorption.absorbOntology o) with
    | none => none
    | some (defs, p) =>
      match queryToInclusions defs (.subClassOf (.named a) (.named b)) with
      | some [q] =>
        if q.sub.hasNoAnon && q.sup.hasNoAnon then
          (Termination.decideSROIQDWithCandidate? (counterProblem p q)).map fun r => !r.1
        else none
      | _ => none

/-- Decide `o ⊨ a ⊑ b`, returning a checked countermodel when the bounded tableau finds one. -/
def exactSub? (o : Ontology) (a b : IRI) : Option (Bool × Option SROIQDModel) :=
  match counterEvidence? o a b with
  | some r => some r
  | none =>
    match absorbedExact? o a b with
    | some t => some (t, none)
    | none => (decidesSubsumption Termination.WiderData.decideWithWiderDataRanges? o a b).map (·, none)

/-- Some world of `m` holds `c` and not `d`. -/
def separatedAt (m : SROIQDModel) (c d : IRI) : Bool :=
  m.graph.worlds.any fun w => eval? m w (.conj (.atom c) (Concept.atom d).dual) == some true

/-- Bounded tableau consistency check of `o` with checked evidence. -/
def boundedSat? (o : Ontology) : Option Bool :=
  match normalizeWithDefs o with
  | none => none
  | some (_, p) =>
    match propose p (Limits.forProblem p) with
    | some ev => if checkConsistency p (Limits.forProblem p).worlds ev then some ev.isModel else none
    | none => none

/-- Decide satisfiability of `o`: bounded tableau with checked evidence, then the exact procedure. -/
def exactSat? (o : Ontology) : Option Bool :=
  match boundedSat? o with
  | some b => some b
  | none => Termination.WiderData.decideWithWiderDataRanges? o

end Sabrina.OWL2.SROIQD
