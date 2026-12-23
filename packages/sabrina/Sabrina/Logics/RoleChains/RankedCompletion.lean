import Sabrina.Logics.RoleChains.RankedCompiler

namespace Sabrina.RoleChains.RankedPaths

open Sabrina.ALC
open TransitivePaths (Below WordPath flipWord)
open PathRegex (Segments)

def Edge (i : Interpretation) (rules : RoleTheory) (chains : List Chain)
    (r : OrientedRole) (x y : i.Domain) : Prop :=
  ∃ word, Generated rules (normalize chains) r word ∧ WordPath i word x y

def complete (i : Interpretation) (rules : RoleTheory) (chains : List Chain) : Interpretation :=
  {i with role := fun r x y => Edge i rules chains (r,false) x y}

end Sabrina.RoleChains.RankedPaths
