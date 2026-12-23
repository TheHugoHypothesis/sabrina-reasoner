import Sabrina.Calculi.Tableau.SROIQD.Termination.Closure
import Sabrina.Logics.RoleChains.RankedCompletion

/-! Finite automaton guards for universal restrictions. The existing ranked
compiler establishes the role language, and its derivative automaton supplies
the states that can be carried on a blocked tableau node. -/

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole)
open Sabrina.RoleChains (PathRegex Word Rank checkRegular)
open Sabrina.RoleChains.RankedPaths (compile normalize Generated)
open Sabrina.RoleChains.TransitivePaths (WordPath)
open Sabrina.OWL2.Datatypes (datatypeMap)

structure Guard where
  state : PathRegex
  filler : Concept
  deriving DecidableEq, Repr

def roleLanguage (rank : Rank) (p : Problem) (r : OrientedRole) : PathRegex :=
  compile rank p.rules (normalize p.chains) r

def guardStates (rank : Rank) (p : Problem) (r : OrientedRole) (c : Concept) : List Guard :=
  let e := roleLanguage rank p r
  (e :: e.residuals).map (fun state => ⟨state,c⟩)

def guards (rank : Rank) (p : Problem) : List Guard :=
  ((clos p).flatMap fun
    | .all r c => guardStates rank p r c
    | _ => []).eraseDups

def Guard.advance (g : Guard) (r : OrientedRole) : List Guard :=
  (g.state.derivative r).map (fun state => ⟨state,g.filler⟩)

def objectReduct (i : Interpretation datatypeMap) : Sabrina.ALC.Interpretation where
  Domain := i.Object
  nonempty := i.objectNonempty
  atom := i.classes
  role := i.objectProperties

/-- A guard asserts the filler at the end of every path accepted by its state. -/
def Guard.Holds (i : Interpretation datatypeMap) (x : i.Object) (g : Guard) : Prop :=
  ∀ w y, g.state.Matches w → WordPath (objectReduct i) w x y → holds i y g.filler

/-- Ordinary concepts and automaton-state labels use a common finite alphabet. -/
def alphabet (rank : Rank) (p : Problem) : List (Concept ⊕ Guard) :=
  (clos p).map Sum.inl ++ (guards rank p).map Sum.inr

end Sabrina.OWL2.SROIQD.Termination
