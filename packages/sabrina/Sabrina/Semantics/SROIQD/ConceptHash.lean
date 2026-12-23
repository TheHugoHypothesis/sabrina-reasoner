import Sabrina.Semantics.SROIQD.Semantics

namespace Sabrina.OWL2.SROIQD

/-- The cached full-depth hash; `hashConceptUpTo` is kept for reference only. -/
def hashConcept (c : Concept) : UInt64 := c.hashCode

end Sabrina.OWL2.SROIQD
