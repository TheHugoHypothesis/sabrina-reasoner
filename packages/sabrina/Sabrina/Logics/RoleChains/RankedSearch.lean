import Sabrina.Logics.RoleChains.RankedCompletion
import Sabrina.Logics.RoleChains.TransitiveSearch

namespace Sabrina.RoleChains.RankedPaths

open Sabrina.ALC
open TransitivePaths (WordPath atomName flagName roleName readRole encode encodeInclusion project signedName Problem)

structure Automaton where
  target : String
  filler : Concept
  initial : PathRegex

structure State where
  filler : Concept
  residual : PathRegex
  deriving DecidableEq

def state (g : Automaton) (p : PathRegex) : State := ⟨g.filler, p.simplify⟩

def automata (rank : Rank) (rules : RoleTheory) (chains : List Chain)
    (tbox : TBox) (root : Concept) : List Automaton :=
  (closure tbox root).filterMap fun
    | .some r c => some ⟨r,c,(compile rank rules (normalize chains) (r,false)).simplify⟩
    | _ => none

def states (gs : List Automaton) : List State :=
  (gs.flatMap fun g => g.initial.residuals.map (state g)).eraseDups

def stateConcept (ss : List State) (s : State) : Concept :=
  if s.residual = .epsilon then encode s.filler else .atom (flagName (ss.idxOf s))

def rulesAt (ss : List State) (g : Automaton) (p : PathRegex)
    (result : Concept) : TBox :=
  (if p.nullable then [⟨encode g.filler,result⟩] else []) ++
    p.letters.flatMap fun s => (p.derivative s).map fun q =>
      ⟨.some (roleName s) (stateConcept ss (state g q)),result⟩

def initialResult (g : Automaton) : Concept := encode (.some g.target g.filler)

def guardBox (gs : List Automaton) : TBox :=
  (gs.flatMap fun g => rulesAt (states gs) g g.initial (initialResult g) ++
    g.initial.residuals.flatMap fun p => rulesAt (states gs) g p (stateConcept (states gs) (state g p))).eraseDups

def inverseNames (gs : List Automaton) : List String :=
  (gs.flatMap fun g => (g.initial :: g.initial.residuals).flatMap fun p =>
    p.letters.filterMap fun s => if s.2 then some s.1 else none).eraseDups

def guardRules (gs : List Automaton) (rules : RoleTheory) : RoleTheory :=
  rules.map (fun (r,s) => (signedName r,signedName s)) ++
    (inverseNames gs).flatMap fun r => ALCHI.inverseRules (roleName (r,false)) (roleName (r,true))

def prepare (rank : Rank) (rules : RoleTheory) (chains : List Chain) (tbox : TBox)
    (root : Concept) : Problem :=
  let gs := automata rank rules chains tbox root
  ⟨guardRules gs rules,tbox.map encodeInclusion ++ guardBox gs,encode root⟩

def reach (i : Interpretation) (s : State) (x : i.Domain) : Prop :=
  ∃ w y, s.residual.Matches w ∧ WordPath i w x y ∧ holds i y s.filler

def expand (i : Interpretation) (ss : List State) : Interpretation :=
  {i with
    atom := fun s x => match s.toList with
      | 'a' :: rest => i.atom (String.ofList rest) x
      | 'g' :: rest => match ss[rest.length]? with
        | some s => reach i s x
        | none => False
      | _ => False
    role := fun r x y => holdsRole i (readRole r) x y}

def check (rank : Rank) (rules : RoleTheory) (chains : List Chain) (tbox : TBox)
    (root : Concept) (e : Certificate) : Bool :=
  let p := prepare rank rules chains tbox root
  checkCertificateUnder p.rules p.tbox p.root e

def search (rank : Rank) (rules : RoleTheory) (chains : List Chain) (tbox : TBox)
    (root : Concept) : Certificate :=
  let p := prepare rank rules chains tbox root
  searchUnder p.rules p.tbox p.root

def claim (rules : RoleTheory) (chains : List Chain) (tbox : TBox) (root : Concept) : Certificate → Prop
  | .model _ => RoleChains.ConceptSat rules chains tbox root
  | .refutation _ => ¬ RoleChains.ConceptSat rules chains tbox root

end Sabrina.RoleChains.RankedPaths
