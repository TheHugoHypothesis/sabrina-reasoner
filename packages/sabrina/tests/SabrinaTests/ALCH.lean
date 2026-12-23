import Sabrina.Logics.ALCH.Hierarchy
import Proofs.Logics.ALCH.Hierarchy

namespace SabrinaTests.ALCH

private def chain : Sabrina.ALCH.Hierarchy := [("r", "t"), ("t", "s")]

-- The inferred pair must exist in the declared direction.
example : ("r", "s") ∈ Sabrina.ALCH.close chain := by decide
example : ("s", "r") ∉ Sabrina.ALCH.close chain := by decide

-- Every branch of a diamond and every member of a cycle occurs once.
example : (Sabrina.ALCH.subroles
    (Sabrina.ALCH.close [("r", "s"), ("r", "t"), ("s", "u"), ("t", "u"), ("u", "s")]) "u").length = 4 :=
  by decide

end SabrinaTests.ALCH
