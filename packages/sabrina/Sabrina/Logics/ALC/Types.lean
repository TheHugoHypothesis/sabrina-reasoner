import Sabrina.Logics.ALC.Semantics

namespace Sabrina.ALC

/-- A row records the concepts true at one element, restricted to the input closure. -/
abbrev Row := List Concept

def subformulas : Concept → List Concept
  | .top => [.top]
  | .atom name => [.atom name]
  | .neg c => .neg c :: subformulas c
  | .conj a b => .conj a b :: (subformulas a ++ subformulas b)
  | .some r c => .some r c :: subformulas c

def axiomForms (ax : Inclusion) : List Concept := subformulas ax.sub ++ subformulas ax.sup

/-- Subformulas of the query and both sides of every inclusion. -/
def closure (tbox : TBox) (root : Concept) : List Concept :=
  (subformulas root ++ tbox.flatMap axiomForms).eraseDups

/-- Enumerate choices of which closure concepts belong to a row. -/
def rows : List Concept → List Row
  | [] => [[]]
  | c :: cs =>
    let rest := rows cs
    rest ++ rest.map (c :: ·)

/-- Boolean constraints on a row, including agreement on all global inclusions. -/
def coherent (row : Row) : Concept → Bool
  | .top => decide (.top ∈ row)
  | .neg c => decide ((.neg c ∈ row) ↔ c ∉ row)
  | .conj a b => decide ((.conj a b ∈ row) ↔ (a ∈ row ∧ b ∈ row))
  | .atom _ | .some _ _ => true

def localCheck (cs : List Concept) (tbox : TBox) (row : Row) : Bool :=
  cs.all (coherent row) && tbox.all (fun ax => decide (ax.sub ∈ row → ax.sup ∈ row))

def candidates (tbox : TBox) (root : Concept) : List Row :=
  let cs := closure tbox root
  (rows cs).filter (localCheck cs tbox)

/-- A role edge may only witness existential concepts that are true at its source. -/
def admitsEdge (cs : List Concept) (role : String) (src dst : Row) : Bool :=
  cs.all fun
    | .some r c => decide (role = r → c ∈ dst → .some r c ∈ src)
    | _ => true

/-- Every existential in a row must have an admissible edge to a witness row. -/
def hasWitnesses (cs : List Concept) (pool : List Row) (row : Row)
    (edge : String → Row → Row → Bool := admitsEdge cs) : Bool :=
  cs.all fun
    | .some r c => !(decide (.some r c ∈ row)) ||
        pool.any (fun dst => decide (c ∈ dst) && edge r row dst)
    | _ => true

end Sabrina.ALC
