import Sabrina.Calculi.Tableau.DecisionProcedure

/-! The finite terminal predicate of the current decision interface cannot
cover every ordinary cyclic input. A total successor relation with at most
one predecessor per object and a predecessor-free root forces infinity. -/

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.OWL2.DecisionProcedure (TerminatingRuleSet)
open Sabrina.RoleChains (checkRegular)

def roleName : IRI := "urn:sabrina:termination:successor"

def forward : OrientedRole := (roleName,false)

def backward : OrientedRole := (roleName,true)

def totalSuccessor : Inclusion := ⟨.top,.some forward .top⟩

def uniquePredecessor : Inclusion := ⟨.top,.max 1 backward .top⟩

def startAssertion : Individual × Concept :=
  (.named "urn:sabrina:termination:start",.max 0 backward .top)

def infiniteChain : Problem :=
  { tbox := [totalSuccessor, uniquePredecessor]
    classAssertions := [startAssertion] }

def infiniteChainOntology : Ontology := infiniteChain.toOntology.reverse

def orbit {α : Type} (f : α → α) (root : α) : Nat → α
  | 0 => root
  | n + 1 => f (orbit f root n)

noncomputable def successorInterpretation : Interpretation datatypeMap :=
  let base := GradedBridge.extend datatypeMap
    ⟨Nat,⟨0⟩,fun _ _ => False,fun _ _ _ => False⟩ (fun _ => 0)
  { base with
    objectProperties := fun r x y => r = topObjectProperty ∨ (r = roleName ∧ y = Nat.succ x)
    topObjectExt := fun _ _ => .inl rfl
    bottomObjectExt := by
      intro _ _
      rintro (h | ⟨h,_⟩)
      · exact (by decide : bottomObjectProperty ≠ topObjectProperty) h
      · exact (by decide : bottomObjectProperty ≠ roleName) h }

def topShortcutProblem : Problem := { root := .conj .top .top }

def topShortcutBranch : Branch := { labels := [(0, topShortcutProblem.root)] }

end Sabrina.OWL2.SROIQD.Termination
