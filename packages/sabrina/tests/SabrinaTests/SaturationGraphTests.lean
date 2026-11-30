import Sabrina.OWL2.Saturation.Graph

namespace SabrinaTests.SaturationGraphTests

open Sabrina.OWL2.SROIQD Sabrina.OWL2.Interned Sabrina.OWL2.SatGraph

private def a : Concept := .lit "urn:test:A" true
private def b : Concept := .lit "urn:test:B" true
private def c : Concept := .lit "urn:test:C" true
private def d : Concept := .lit "urn:test:D" true
private def e : Concept := .lit "urn:test:E" true
private def impossible : Concept := .lit "urn:test:Impossible" true
private def r : Sabrina.ALC.OrientedRole := ("urn:test:r", false)
private def s : Sabrina.ALC.OrientedRole := ("urn:test:s", false)

private def labelsAt (core : CoreTBox p) (st : State) (x : Concept) : Std.HashSet Nat :=
  ((core.table.lookup x).bind fun i => st.nodeOf[i]?).map
    (fun v => st.labels.getD v {}) |>.getD {}

private def labelHolds (core : CoreTBox p) (st : State) (x y : Concept) : Bool :=
  (core.table.lookup y).any (labelsAt core st x).contains

-- Complements arriving after a nested union force its remaining alternative, which can
-- trigger another inclusion. Exhausting the same union at a different source closes it.
private def unionProblem : Problem := {
  tbox := [⟨a, .disj b (.disj c d)⟩, ⟨a, b.dual⟩, ⟨a, c.dual⟩, ⟨d, e⟩,
    ⟨impossible, b.dual⟩, ⟨impossible, c.dual⟩, ⟨impossible, d.dual⟩,
    ⟨impossible, .disj b (.disj c d)⟩] }
private def unionCore := CoreTBox.build unionProblem
private def unionRun :=
  run unionCore ["urn:test:A", "urn:test:Impossible"]

#guard labelHolds unionCore unionRun.2.state a d
#guard labelHolds unionCore unionRun.2.state a e
#guard ((unionCore.table.lookup impossible).bind fun i => unionRun.2.state.nodeOf[i]?).any
  (fun v => unionRun.2.state.clashed.getD v false)

-- The filler gains C after the edge exists. Its r-edge also witnesses ∃s.C, which fires
-- the inclusion at A. A declared class with no inclusions still has a representative.
private def witnessProblem : Problem := {
  tbox := [⟨a, .some r b⟩, ⟨b, c⟩, ⟨.some s c, d⟩, ⟨.min 1 s c, e⟩]
  rules := [(r, s)] }
private def witnessCore := CoreTBox.build witnessProblem [.top, e]
private def witnessRun := run witnessCore ["urn:test:A", "urn:test:E"]

#guard labelHolds witnessCore witnessRun.2.state a d
#guard labelHolds witnessCore witnessRun.2.state a e
#guard labelHolds witnessCore witnessRun.2.state e e
#guard !labelHolds witnessCore witnessRun.2.state e d

end SabrinaTests.SaturationGraphTests
