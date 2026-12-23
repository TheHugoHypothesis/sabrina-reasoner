import Sabrina.Calculi.Tableau.SROIQD.Termination.TextbookSRIQUniversal
import Sabrina.Calculi.Tableau.SROIQD.Termination.TextbookSRIQBridge
import Sabrina.Calculi.Tableau.SROIQD.Termination.TextbookSRIQDecision
import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQDecidable

/-! Textbook SRIQ ABox syntax, semantics (without a unique-name assumption),
two-way model preservation to typed OWL 2 ontologies, source-fragment admission
characterization, and fuel-free decision via the cyclic forest solver and finite
grounding for the universal fragment.

Following Horrocks, Kutz, and Sattler (*The Irresistible SRIQ* / *The Even More
Irresistible SROIQ*, Sections 2.1–2.2), individual names are mapped to the
object domain by an arbitrary function `individuals : String → Object` (no
unique-name assumption). Negated role assertions `¬R(a, b)` are supported for
arbitrary (including inverse and composite) roles `R` in both the textbook
semantics and the forest solver; the stricter simplicity predicate
`ABoxAssertion.simpleNegRole` is also recorded for comparison. -/

namespace Sabrina.OWL2.SROIQD.TextbookSRIQ

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank checkRegular findRank)
open Sabrina.OWL2.SROIQD.Termination.BlockedForest
  (decideSROIQBool)

/-! ### 2. Typed OWL 2 translation and two-way model preservation -/

def encodeInd (a : String) : Individual := .named (encodeName a)

def ABoxAssertion.toOWL : ABoxAssertion → Axiom
  | .concept c a => .classAssertion c.toOWL (encodeInd a)
  | .role r a b => .objectAssertion r.toOWL (encodeInd a) (encodeInd b)
  | .negRole r a b => .negativeObjectAssertion r.toOWL (encodeInd a) (encodeInd b)
  | .same a b => .sameIndividuals [encodeInd a, encodeInd b]
  | .different a b => .differentIndividuals [encodeInd a, encodeInd b]

def KnowledgeBase.toOWL (kb : KnowledgeBase) : Ontology :=
  kb.tboxRBox.toOWL ++ kb.abox.map ABoxAssertion.toOWL

def Model.toALC' (m : Model) : ALC.Interpretation :=
  ⟨m.Object, m.nonempty, m.classes, m.relations⟩

/-- Forget the data sort and read the translated object and individual signature. -/
def ABoxModel.fromOWL {d : DatatypeMap} (i : Interpretation d) : ABoxModel where
  toModel := Model.fromOWL i
  individuals := GradedBridge.reductNom i

/-- Expand an ABox object model to an OWL 2 interpretation over any datatype map,
preserving the object carrier, all translated relations, and all individual
denotations (including non-injective name assignments). -/
noncomputable def ABoxModel.toOWL (m : ABoxModel) (d : DatatypeMap) : Interpretation d :=
  GradedBridge.extend d m.toModel.toALC' m.individuals

/-- Structural invariant satisfied by every `Problem` produced by normalizing
a translated textbook `KnowledgeBase`: root `⊤`, core object-only SROIQ syntax,
and empty data/key components. -/
structure PureTextbookProblem (p : Problem) : Prop where
  root : p.root = .top
  tbox : ∀ q ∈ p.tbox, q.sub.isSROIQ = true ∧ q.sup.isSROIQ = true
  rules : ∀ rs ∈ p.rules, isCoreObjPropIRI rs.1.1 = true ∧ isCoreObjPropIRI rs.2.1 = true
  chains : ∀ c ∈ p.chains, isCoreObjPropIRI c.head = true ∧ ∀ r ∈ c.bodyNames, isCoreObjPropIRI r = true
  reflexive : ∀ r ∈ p.chars.reflexive, isCoreObjPropIRI r = true
  irreflexive : ∀ r ∈ p.chars.irreflexive, isCoreObjPropIRI r = true
  asymmetric : ∀ r ∈ p.chars.asymmetric, isCoreObjPropIRI r = true
  disjoint : ∀ rs ∈ p.chars.disjoint, isCoreObjPropIRI rs.1.1 = true ∧ isCoreObjPropIRI rs.2.1 = true
  classAssertions : ∀ ac ∈ p.classAssertions, ac.2.isSROIQ = true
  objAssertions : ∀ rab ∈ p.objAssertions, isCoreObjPropIRI rab.1 = true
  negObjAssertions : ∀ rab ∈ p.negObjAssertions, isCoreObjPropIRI rab.1 = true
  keys : p.keys = []
  subData : p.subData = []
  disjointData : p.disjointData = []
  funcData : p.funcData = []
  dataRanges : p.dataRanges = []
  dataAssertions : p.dataAssertions = []
  negDataAssertions : p.negDataAssertions = []

def IsTextbookAxiom (ax : Axiom) : Prop :=
  (∃ c₁ c₂ : Concept, ax = .subClassOf c₁.toOWL c₂.toOWL) ∨
  (∃ a : Inclusion, ax = a.toOWL) ∨
  (∃ a : RoleAssertion, ax = a.toOWL) ∨
  (∃ a : ABoxAssertion, ax = a.toOWL)

/-! ### 4. Fuel-free decision procedure via the cyclic forest solver -/

/-- Source-fragment admission boundary for a textbook `KnowledgeBase`: since
translation and normalization always succeed with `p.root = .top` and pure core
object syntax, admission reduces exactly to normalized simplicity and existence
of a regular rank. -/
def KnowledgeBase.RankAdmitted (kb : KnowledgeBase) : Prop :=
  ∃ (p : Problem) (rank : Rank),
    Normalize.normalizeWithDefs kb.toOWL = some ([], p) ∧
    p.checkSimple = true ∧
    checkRegular rank p.rules p.chains = true

/-- Terminating, fuel-free satisfiability decision for an admitted textbook
SRIQ knowledge base (TBox + RBox + ABox without UNA) via the cyclic forest
solver `decideSROIQBool`. `none` indicates a role hierarchy outside the
numeric-rank / simplicity boundary. -/
def KnowledgeBase.decideRanked? (kb : KnowledgeBase) : Option Bool :=
  (Normalize.normalizeWithDefs kb.toOWL).bind fun (_, p) =>
    (findRank p.rules p.chains).bind fun rank =>
      if h : p.root = .top ∧ p.isSROIQ rank = true then
        some (decideSROIQBool h.2)
      else none

/-- Admission is the union of the ranked forest solver and the universal
fragment, whose finite grounding does not require a role rank. -/
def KnowledgeBase.Admitted (kb : KnowledgeBase) : Prop :=
  kb.RankAdmitted ∨ kb.isUniversal = true

/-- Keep existing ranked verdicts and use finite grounding for universal input
outside the ranked fragment. `none` indicates that neither path applies. -/
def KnowledgeBase.decide? (kb : KnowledgeBase) : Option Bool :=
  match kb.decideRanked? with
  | some b => some b
  | none => if h : kb.isUniversal = true then some (kb.decideUniversal h) else none

end Sabrina.OWL2.SROIQD.TextbookSRIQ
