import Sabrina.Engines.Saturation.Graph
import Sabrina.Kernel.SaturationCompleteness
import Sabrina.Procedures.Classification.SaturationClassifier
import Sabrina.Strategy.Pipeline.Runtime
import Proofs.Engines.Saturation.Graph
import Proofs.Kernel.SaturationCompleteness.Spec
import Proofs.Kernel.SaturationCompleteness.UnravelDomain
import Proofs.Kernel.SaturationCompleteness.ClosedRel
import Proofs.Kernel.SaturationCompleteness.Cardinality
import Proofs.Kernel.SaturationCompleteness.TruthLemma
import Proofs.Kernel.SaturationCompleteness.ModelTheorem
import Proofs.Kernel.SaturationCompleteness.CertifyCore
import Proofs.Kernel.SaturationCompleteness.CertifyLabels
import Proofs.Kernel.SaturationCompleteness.CertifySatClosed
import Proofs.Procedures.Classification.SaturationClassifier
import Proofs.Strategy.Pipeline.Runtime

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

private def nodeOf (core : CoreTBox p) (st : State) (x : Concept) : Option Nat :=
  (core.table.lookup x).bind fun i => st.nodeOf[i]?

private def clashedAt (core : CoreTBox p) (st : State) (x : Concept) : Bool :=
  (nodeOf core st x).any (st.clashed.getD · false)

-- A receives its universal after the shared witness exists. E has the same requirements
-- in the opposite order. Both use the same scoped witness, while B retains its own labels.
-- The scoped B can witness itself around a cycle with the very same requirements.
private def scopedProblem : Problem := {
  tbox := [⟨a, .some r b⟩, ⟨a, d⟩, ⟨d, .conj (.all s c) (.all r impossible)⟩,
    ⟨e, .conj (.all r impossible) (.all s c)⟩, ⟨e, .some r b⟩,
    ⟨.conj b c, .some r b⟩, ⟨.conj b c, .conj (.all r c) (.all r impossible)⟩,
    ⟨.some r c, impossible⟩]
  rules := [(r, s)] }
private def scopedCore := CoreTBox.build scopedProblem
private def scopedRun := run scopedCore ["urn:test:A", "urn:test:B", "urn:test:E"]

#guard labelHolds scopedCore scopedRun.2.state a impossible
#guard labelHolds scopedCore scopedRun.2.state e impossible
#guard !labelHolds scopedCore scopedRun.2.state b c
#guard scopedRun.2.state.scopedNodes.size == 1

-- A forced contradictory filler closes only A. The representative and C's witness
-- remain available for satisfiable sources.
private def clashProblem : Problem := {
  tbox := [⟨a, .min 2 r b⟩, ⟨a, d⟩, ⟨d, .all r impossible⟩,
    ⟨b, impossible.dual⟩, ⟨c, .some r b⟩] }
private def clashCore := CoreTBox.build clashProblem
private def clashRun := run clashCore ["urn:test:A", "urn:test:B", "urn:test:C"]

#guard clashedAt clashCore clashRun.2.state a
#guard !clashedAt clashCore clashRun.2.state b
#guard !clashedAt clashCore clashRun.2.state c

-- Functionality across sub-roles forces two requirements onto one witness.
private def functionalProblem : Problem := {
  tbox := [⟨a, .some r b⟩, ⟨a, .some s c⟩, ⟨a, .max 1 s .top⟩,
    ⟨.conj b c, d⟩, ⟨.some r d, e⟩, ⟨impossible, .min 2 r b⟩,
    ⟨impossible, .max 1 s .top⟩]
  rules := [(r, s)] }
private def functionalCore := CoreTBox.build functionalProblem
private def functionalRun := run functionalCore ["urn:test:A", "urn:test:B", "urn:test:Impossible"]

#guard labelHolds functionalCore functionalRun.2.state a e
#guard !labelHolds functionalCore functionalRun.2.state b c
#guard clashedAt functionalCore functionalRun.2.state impossible
#guard !clashedAt functionalCore functionalRun.2.state a

private def selfProblem : Problem := {
  tbox := [⟨a, .self r true⟩, ⟨a, .all s b⟩, ⟨.some s b, c⟩,
    ⟨impossible, .self s false⟩, ⟨impossible, .self r true⟩]
  rules := [(r, s)] }
private def selfCore := CoreTBox.build selfProblem
private def selfRun := run selfCore ["urn:test:A", "urn:test:Impossible"]

#guard labelHolds selfCore selfRun.2.state a c
#guard clashedAt selfCore selfRun.2.state impossible

private def nominal : Concept := .nom (.named "urn:test:individual") true
private def nominalProblem : Problem := {
  tbox := [⟨a, nominal⟩, ⟨nominal, b⟩, ⟨a, c⟩, ⟨e, .some r nominal⟩] }
private def nominalCore := CoreTBox.build nominalProblem
private def nominalRun := run nominalCore ["urn:test:A", "urn:test:E"]

#guard labelHolds nominalCore nominalRun.2.state a b
#guard !labelHolds nominalCore nominalRun.2.state nominal c
#guard (nodeOf nominalCore nominalRun.2.state e).any (nominalRun.2.nominalDependent.getD · false)

private def t : Sabrina.ALC.OrientedRole := ("urn:test:t", false)
private def chainProblem : Problem := {
  tbox := [⟨a, .some r b⟩, ⟨b, .some s c⟩, ⟨.some t c, d⟩]
  chains := [⟨[r, s], t.1⟩] }
private def chainCore := CoreTBox.build chainProblem
private def chainRun := run chainCore ["urn:test:A"]

#guard labelHolds chainCore chainRun.2.state a d

private def deadAlternativeProblem : Problem := {
  tbox := [⟨a, .disj b c⟩, ⟨b, .bottom⟩, ⟨c, d⟩] }
private def deadAlternativeCore := CoreTBox.build deadAlternativeProblem
private def deadAlternativeRun := run deadAlternativeCore ["urn:test:A"]

#guard labelHolds deadAlternativeCore deadAlternativeRun.2.state a d

private def booleanProblem : Problem :=
  { tbox := [⟨a, c⟩, ⟨a, d⟩, ⟨.disj b (.conj c d), e⟩] }
private def booleanCore := CoreTBox.build booleanProblem
private def booleanRun := run booleanCore ["urn:test:A", "urn:test:C"]

#guard labelHolds booleanCore booleanRun.2.state a e
#guard !labelHolds booleanCore booleanRun.2.state c e

-- A chain can supply an existential fact before its universal endpoint is scoped.
-- The remaining nonlocal universal must keep the source critical.
private def chainUniversalProblem : Problem := {
  tbox := [⟨a, .some r b⟩, ⟨b, .some s c⟩, ⟨a, .all t d⟩]
  chains := [⟨[r, s], t.1⟩] }
private def chainUniversalCore := CoreTBox.build chainUniversalProblem
private def chainUniversalRun := run chainUniversalCore ["urn:test:A"]

#guard (nodeOf chainUniversalCore chainUniversalRun.2.state a).any
  (chainUniversalRun.2.critical.getD · false)

-- Qualification matters. C's witness cannot be merged into B's by a bound on D.
private def qualifiedProblem : Problem := {
  tbox := [⟨a, .some r b⟩, ⟨a, .some r c⟩, ⟨a, .max 1 r d⟩,
    ⟨b, d⟩, ⟨c, d.dual⟩, ⟨.conj b c, impossible⟩, ⟨.some r impossible, e⟩] }
private def qualifiedCore := CoreTBox.build qualifiedProblem
private def qualifiedRun := run qualifiedCore ["urn:test:A"]

#guard !labelHolds qualifiedCore qualifiedRun.2.state a e
#guard !clashedAt qualifiedCore qualifiedRun.2.state a

-- Individuals are nominal seeds in the same graph.
private def ia : Sabrina.OWL2.Individual := .named "urn:test:ia"
private def ib : Sabrina.OWL2.Individual := .named "urn:test:ib"

private def aboxRun (q : Problem) : ABoxStatus :=
  let abox := aboxSeeds q
  let core := CoreTBox.build q (a :: b :: abox.concepts)
  (runWithABox core ["urn:test:A", "urn:test:B"] abox).2.2

-- `A(a)` with `A ⊑ ¬A`: the individual's node clashes, so the ontology is inconsistent.
#guard (aboxRun { tbox := [⟨a, a.dual⟩], classAssertions := [(ia, a)] }).inconsistent
-- `a = b` together with `a ≠ b` is inconsistent.
#guard (aboxRun { sameInds := [(ia, ib)], diffInds := [(ia, ib)] }).inconsistent
-- `A(a)`, `r(a, b)`, `A ⊑ ∃r.B`: consistent and fully certified.
private def consistentABox : Problem :=
  { tbox := [⟨a, .some r b⟩], classAssertions := [(ia, a)], objAssertions := [(r.1, ia, ib)] }
#guard !(aboxRun consistentABox).inconsistent
#guard !(aboxRun consistentABox).incomplete
-- `¬r(a, b)` contradicts the asserted `r(a, b)`.
#guard (aboxRun { objAssertions := [(r.1, ia, ib)], negObjAssertions := [(r.1, ia, ib)] }).inconsistent

-- Data restrictions are decided per node with the exact data CSP.
private def dp : Sabrina.OWL2.IRI := "urn:test:dp"
private def intLit (v : String) : Sabrina.OWL2.Literal :=
  ⟨v, "http://www.w3.org/2001/XMLSchema#integer"⟩
-- A functional data property with two different values is inconsistent.
private def functionalClash : Problem :=
  { funcData := [dp], dataAssertions := [(dp, ia, intLit "1"), (dp, ia, intLit "2")] }
#guard (aboxRun functionalClash).inconsistent
-- A domain fires on a data assertion: `∃dp.Literal ⊑ B` with `B ⊑ ¬B` is inconsistent.
private def domainClash : Problem :=
  { tbox := [⟨.dataSome dp (.datatype Sabrina.OWL2.literalDatatype), b⟩, ⟨b, b.dual⟩],
    dataAssertions := [(dp, ia, intLit "1")] }
#guard (aboxRun domainClash).inconsistent
-- The same data without the contradiction stays consistent.
private def domainOk : Problem :=
  { tbox := [⟨.dataSome dp (.datatype Sabrina.OWL2.literalDatatype), b⟩],
    dataAssertions := [(dp, ia, intLit "1")] }
#guard !(aboxRun domainOk).inconsistent

-- Role characteristics on edges between distinct nodes.
private def tr : Sabrina.ALC.OrientedRole := ("urn:test:t", false)
private def charRun (q : Problem) : CoreTBox q × Result :=
  let core := CoreTBox.build q [a]
  (core, (run core ["urn:test:A"]).2)
private def criticalAt (core : CoreTBox p) (res : Result) (x : Concept) : Bool :=
  (nodeOf core res.state x).any (res.critical.getD · false)
-- `t ⊑ r`, `t ⊑ s`, `r` and `s` disjoint: a forced `t`-edge violates disjointness.
private def disjointEdge : Problem :=
  { tbox := [⟨a, .some tr b⟩], rules := [(tr, r), (tr, s)], chars := { disjoint := [(r, s)] } }
#guard clashedAt (charRun disjointEdge).1 (charRun disjointEdge).2.state a
-- `t ⊑ r`, `t ⊑ r⁻`, `r` asymmetric: a forced `t`-edge violates asymmetry.
private def asymEdge : Problem :=
  { tbox := [⟨a, .some tr b⟩], rules := [(tr, r), (tr, (r.1, true))],
    chars := { asymmetric := [r.1] } }
#guard clashedAt (charRun asymEdge).1 (charRun asymEdge).2.state a
-- A plain `r`-edge to a fresh successor is compatible with asymmetry and irreflexivity.
private def asymOk : Problem :=
  { tbox := [⟨a, .some r b⟩], chars := { asymmetric := [r.1], irreflexive := [r.1] } }
#guard !clashedAt (charRun asymOk).1 (charRun asymOk).2.state a
#guard !criticalAt (charRun asymOk).1 (charRun asymOk).2 a
-- A reflexive loop counts as a neighbour under `≤1 r`, so the node is critical.
private def reflexiveBound : Problem :=
  { tbox := [⟨a, .conj (.some r b) (.max 1 r .top)⟩], chars := { reflexive := [r.1] } }
#guard criticalAt (charRun reflexiveBound).1 (charRun reflexiveBound).2 a
-- A functional role with one asserted successor leaves the individual certified.
private def functionalOne : Problem :=
  { tbox := [⟨.top, .max 1 r .top⟩], objAssertions := [(r.1, ia, ib)] }
#guard !(aboxRun functionalOne).incomplete
-- Two asserted successors under a functional role may merge the individuals: not certified.
private def ic : Sabrina.OWL2.Individual := .named "urn:test:ic"
private def functionalTwo : Problem :=
  { tbox := [⟨.top, .max 1 r .top⟩], objAssertions := [(r.1, ia, ib), (r.1, ia, ic)] }
#guard (aboxRun functionalTwo).incomplete

-- Saturation certification (`certifyCoreProblem` + `certifySatClosed`) across all SROIQ(D) features.
private def certABoxOk (q : Problem) : Bool :=
  let abox := aboxSeeds q
  let core := CoreTBox.build q (.top :: a :: b :: abox.concepts)
  let (_, res, _) := runWithABox core ["urn:test:A", "urn:test:B"] abox
  Verification.certifyCoreProblem core &&
  Verification.certifySatClosed core res.state res.critical

#guard certABoxOk consistentABox
#guard certABoxOk domainOk
#guard certABoxOk asymOk
#guard certABoxOk reflexiveBound
#guard certABoxOk functionalOne

-- `ConjRefuted`: non-positive antecedent `X ⊓ ≥2 r.B ⊑ C` is refuted on active nodes `A, B` (missing `X`),
-- whereas `A ⊓ ≥2 r.B ⊑ C` marks `A` critical (leaving `B` active) so `certifySatClosed` succeeds,
-- and forging `A` as active is soundly rejected by `certifySatClosed`.
private def conjRefutedProb : Problem :=
  { tbox := [⟨.conj (.lit "urn:test:X" true) (.min 2 r b), .lit "urn:test:C" true⟩] }
private def conjUnrefutedProb : Problem :=
  { tbox := [⟨.conj a (.min 2 r b), .lit "urn:test:C" true⟩] }
#guard certABoxOk conjRefutedProb
#guard certABoxOk conjUnrefutedProb
#guard criticalAt (charRun conjUnrefutedProb).1 (charRun conjUnrefutedProb).2 a
#guard !criticalAt (charRun conjUnrefutedProb).1 (charRun conjUnrefutedProb).2 b
#guard let (core, res) := charRun conjUnrefutedProb
  !Verification.certifySatClosed core res.state (Array.replicate res.state.rep.size false)

-- Disjoint inverse roles on an edge (`t ⊑ r⁻`, `t ⊑ s⁻`, `r` disjoint `s`) must clash.
private def disjointInvEdge : Problem :=
  { tbox := [⟨a, .some tr b⟩], rules := [(tr, (r.1, true)), (tr, (s.1, true))],
    chars := { disjoint := [(r, s)] } }
#guard clashedAt (charRun disjointInvEdge).1 (charRun disjointInvEdge).2.state a

-- Pure certified global-saturation classification on a non-EL ontology with
-- inverse properties, universal restrictions, equivalences, and an unsatisfiable class.
private def v4PureOnt : Sabrina.OWL2.Ontology := [
  .subClassOf (.named "urn:v4:Dog") (.named "urn:v4:Mammal"),
  .subClassOf (.named "urn:v4:Mammal") (.named "urn:v4:Animal"),
  .equivalentClasses [.named "urn:v4:Canine", .named "urn:v4:Dog"],
  .disjointClasses [.named "urn:v4:Cat", .named "urn:v4:Dog"],
  .subClassOf (.named "urn:v4:CatDog") (.named "urn:v4:Cat"),
  .subClassOf (.named "urn:v4:CatDog") (.named "urn:v4:Dog"),
  .subClassOf (.named "urn:v4:Owner") (.objectSome (.named "urn:v4:owns") (.named "urn:v4:Dog")),
  .objectPropertyRange (.inverse "urn:v4:owns") (.named "urn:v4:Person")
]
private def v4PureClasses : List Sabrina.OWL2.IRI :=
  ["urn:v4:Dog", "urn:v4:Canine", "urn:v4:Mammal", "urn:v4:Animal",
   "urn:v4:Cat", "urn:v4:CatDog", "urn:v4:Owner", "urn:v4:Person"]

#guard match Sabrina.OWL2.Classifiers.classifyPureSaturation v4PureOnt v4PureClasses with
  | some h =>
    h.consistent &&
    h.unsatisfiable == ["urn:v4:CatDog"] &&
    h.subsumptions.contains ("urn:v4:Dog", "urn:v4:Canine") &&
    h.subsumptions.contains ("urn:v4:Canine", "urn:v4:Animal") &&
    h.subsumptions.contains ("urn:v4:Owner", "urn:v4:Person") &&
    !h.subsumptions.contains ("urn:v4:Animal", "urn:v4:Dog")
  | none => false

-- Inconsistent ABox detected directly by pure saturation classifier.
private def v4InconsistentOnt : Sabrina.OWL2.Ontology := [
  .disjointClasses [.named "urn:v4:A", .named "urn:v4:B"],
  .classAssertion (.named "urn:v4:A") (.named "urn:v4:x"),
  .classAssertion (.named "urn:v4:B") (.named "urn:v4:x")
]
#guard match Sabrina.OWL2.Classifiers.classifyPureSaturation v4InconsistentOnt ["urn:v4:A", "urn:v4:B"] with
  | some h => !h.consistent
  | none => false

-- Hybrid ontology (non-critical classes certified by saturation + critical disjunction class).
private def v4HybridOnt : Sabrina.OWL2.Ontology := [
  .subClassOf (.named "urn:v4:P") (.union (.named "urn:v4:Q") (.named "urn:v4:R")),
  .subClassOf (.named "urn:v4:Q") (.named "urn:v4:S"),
  .subClassOf (.named "urn:v4:R") (.named "urn:v4:S"),
  .subClassOf (.named "urn:v4:T") (.objectAll (.named "urn:v4:rel") (.named "urn:v4:S"))
]
private def v4HybridClasses : List Sabrina.OWL2.IRI :=
  ["urn:v4:P", "urn:v4:Q", "urn:v4:R", "urn:v4:S", "urn:v4:T"]

#guard match Sabrina.OWL2.Classifiers.analyzeSaturation v4HybridOnt v4HybridClasses with
  | some sat =>
    sat.certified && sat.nonCritical.contains "urn:v4:Q" &&
    sat.nonCritical.contains "urn:v4:S" && sat.criticalCount == 1
  | none => false

#guard match Sabrina.OWL2.Classifiers.classifyOntologyFastRuntime v4HybridOnt with
  | some h =>
    h.consistent &&
    h.subsumptions.contains ("urn:v4:P", "urn:v4:S") &&
    !h.subsumptions.contains ("urn:v4:P", "urn:v4:Q") &&
    !h.subsumptions.contains ("urn:v4:P", "urn:v4:R")
  | none => false

-- Per-role regular-chain automaton (`RoleAuto`) wired into global saturation & certifier.
-- Composed chains `r ∘ s ⊑ t`, `t ∘ u ⊑ v` with:
--   - chain consequence `A ⊑ ∃r.∃s.∃u.D`, `∃v.D ⊑ E` deriving `A ⊑ E`;
--   - global domain/range universal `⊤ ⊑ ∀v.F` on chain-affected role `v`;
--   - unrelated role `p` edge on `U ⊑ ∃p.B` must keep `U` non-critical and `certifySatClosed = true`.
private def v42ComposedOnt : Sabrina.OWL2.Ontology := [
  .subObjectPropertyChain [.named "urn:v42:r", .named "urn:v42:s"] (.named "urn:v42:t"),
  .subObjectPropertyChain [.named "urn:v42:t", .named "urn:v42:u"] (.named "urn:v42:v"),
  .subClassOf (.named "urn:v42:A")
    (.objectSome (.named "urn:v42:r")
      (.objectSome (.named "urn:v42:s")
        (.objectSome (.named "urn:v42:u") (.named "urn:v42:D")))),
  .subClassOf (.objectSome (.named "urn:v42:v") (.named "urn:v42:D")) (.named "urn:v42:E"),
  .objectPropertyRange (.named "urn:v42:v") (.named "urn:v42:F"),
  .subClassOf (.named "urn:v42:U") (.objectSome (.named "urn:v42:p") (.named "urn:v42:B"))
]
private def v42ComposedClasses : List Sabrina.OWL2.IRI :=
  ["urn:v42:A", "urn:v42:B", "urn:v42:D", "urn:v42:E", "urn:v42:F", "urn:v42:U"]

-- Without `D ⊑ F`, `A` has an open forward chain `A -r-> -s-> -u-> D` under `∀v.F` so `A` is
-- genuinely critical, while `U` (with unrelated edge `p`) stays non-critical and certified.
#guard match Sabrina.OWL2.Classifiers.analyzeSaturation v42ComposedOnt v42ComposedClasses with
  | some sat =>
    sat.certified &&
    !sat.nonCritical.contains "urn:v42:A" &&
    sat.nonCritical.contains "urn:v42:U" &&
    sat.nonCritical.contains "urn:v42:B" &&
    sat.criticalCount == 1
  | none => false

-- Once `D ⊑ F` closes the chain universal target, all 6 classes (including `A`) become non-critical
-- and `classifyPureSaturation` settles the entire ontology directly, deriving `A ⊑ E`.
private def v42ComposedClosedOnt : Sabrina.OWL2.Ontology :=
  .subClassOf (.named "urn:v42:D") (.named "urn:v42:F") :: v42ComposedOnt

#guard match Sabrina.OWL2.Classifiers.analyzeSaturation v42ComposedClosedOnt v42ComposedClasses with
  | some sat =>
    sat.certified &&
    sat.nonCritical.contains "urn:v42:A" &&
    sat.nonCritical.contains "urn:v42:U" &&
    sat.criticalCount == 0
  | none => false

#guard match Sabrina.OWL2.Classifiers.classifyPureSaturation v42ComposedClosedOnt v42ComposedClasses with
  | some h =>
    h.consistent &&
    h.subsumptions.contains ("urn:v42:A", "urn:v42:E") &&
    !h.subsumptions.contains ("urn:v42:U", "urn:v42:E") &&
    !h.subsumptions.contains ("urn:v42:U", "urn:v42:F")
  | none => false

-- Left-recursive & transitive chains (`r ∘ s ⊑ s`, `s ∘ s ⊑ s`):
-- `buildCertifiedRoleAuto` succeeds, `certifySatClosed` passes, and unrelated edges stay non-critical.
private def v42RecOnt : Sabrina.OWL2.Ontology := [
  .subObjectPropertyChain [.named "urn:v42r:r", .named "urn:v42r:s"] (.named "urn:v42r:s"),
  .transitiveObjectProperty (.named "urn:v42r:s"),
  .objectPropertyRange (.named "urn:v42r:s") (.named "urn:v42r:G"),
  .subClassOf (.named "urn:v42r:X")
    (.objectSome (.named "urn:v42r:r") (.objectSome (.named "urn:v42r:s") (.named "urn:v42r:Y"))),
  .subClassOf (.objectSome (.named "urn:v42r:s") (.named "urn:v42r:Y")) (.named "urn:v42r:Z"),
  .subClassOf (.named "urn:v42r:W") (.objectSome (.named "urn:v42r:other") (.named "urn:v42r:Y"))
]
private def v42RecClasses : List Sabrina.OWL2.IRI :=
  ["urn:v42r:X", "urn:v42r:Y", "urn:v42r:Z", "urn:v42r:G", "urn:v42r:W"]

#guard match Sabrina.OWL2.Classifiers.classifyPureSaturation v42RecOnt v42RecClasses with
  | some h =>
    h.consistent &&
    h.subsumptions.contains ("urn:v42r:X", "urn:v42r:Z") &&
    !h.subsumptions.contains ("urn:v42r:W", "urn:v42r:Z")
  | none => false

-- Non-regular cyclic role hierarchy falls back gracefully (`buildCertifiedRoleAuto = none`).
private def v42NonRegProb : Problem := {
  tbox := [⟨a, .some r b⟩],
  chains := [
    { head := "urn:test:r", body := [r, s] },
    { head := "urn:test:s", body := [s, r] }
  ]
}
private def v42NonRegCore := CoreTBox.build v42NonRegProb [.top, a, b]
#guard (buildCertifiedRoleAuto v42NonRegCore v42NonRegCore.index).isNone

-- Certified automaton built on regular composed chain hierarchy (`buildCertifiedRoleAuto = some`).
private def v42RegProb : Problem := {
  tbox := [⟨a, .some r b⟩],
  chains := [
    { head := "urn:test:t", body := [r, s] },
    { head := "urn:test:t", body := [("urn:test:t", false), ("urn:test:t", false)] }
  ]
}
private def v42RegCore := CoreTBox.build v42RegProb [.top, a, b]
#guard (buildCertifiedRoleAuto v42RegCore v42RegCore.index).isSome

end SabrinaTests.SaturationGraphTests
