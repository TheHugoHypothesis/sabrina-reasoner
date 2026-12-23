import Sabrina.Calculi.Tableau.SROIQD.ConceptDedup
import Sabrina.Calculi.Tableau.SROIQD.Search

/-! Finite alphabet for ordinary concept labels. The existing `Concept.dual`
is a semantic complement. Applying it to a data quantifier twice adds two
explicit complements to its range. The tableau uses duals at specific
rule premises, so it needs closure under those uses of duality. -/

namespace Sabrina.OWL2.SROIQD.Termination

/-- Collect a concept, its dual, and the same pair for every object subconcept. -/
def paired : Concept → List Concept
  | c@(.conj a b) | c@(.disj a b) => [c, c.dual] ++ paired a ++ paired b
  | c@(.some _ a) | c@(.all _ a) | c@(.min _ _ a) | c@(.max _ _ a) =>
    [c, c.dual] ++ paired a
  | c => [c, c.dual]

/-- Subconcepts and the extra label introduced when a qualified upper bound
splits on membership in its filler. Clashes only inspect labels. -/
def operands : Concept → List Concept
  | .conj a b | .disj a b => [a,b]
  | .some _ a | .all _ a | .min _ _ a => [a]
  | .max _ _ a => [a,a.dual]
  | _ => []

/-- Root and input concepts that can enter a branch without a parent label.
Initialization binds every ABox individual with a positive nominal. -/
def seeds (p : Problem) : List Concept :=
  p.root :: p.tbox.flatMap (fun q => [q.sub,q.sup]) ++
    p.classAssertions.map Prod.snd ++ p.keys.map KeyAxiom.cls ++
    p.allIndividuals.map (fun a => .nom a true)

def clos (p : Problem) : List Concept :=
  (.top :: .bottom :: (seeds p).flatMap paired).eraseDups

private def closIndexed (p : Problem) : List Concept :=
  eraseConceptDups (.top :: .bottom :: (seeds p).flatMap paired)

@[csimp] private theorem clos_eq_indexed : clos = closIndexed := rfl

/-- Enumerate a label set once in the fixed alphabet order. -/
def labelSet (p : Problem) (s : Branch) (x : Nat) : List Concept :=
  (clos p).filter fun c => s.labels.contains (x,c)

/-- All subsets, represented in the order of the alphabet. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | c :: cs =>
    let rest := subsets cs
    rest ++ rest.map (c :: ·)

def doubleComplements (d : DataRange) : Nat → DataRange
  | 0 => d
  | n + 1 => .complement (.complement (doubleComplements d n))

end Sabrina.OWL2.SROIQD.Termination
