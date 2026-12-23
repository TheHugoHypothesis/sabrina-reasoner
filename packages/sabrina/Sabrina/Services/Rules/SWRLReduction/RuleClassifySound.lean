import Sabrina.Services.Rules.SWRLReduction.RuleClassify
import Sabrina.Strategy.Pipeline.FallbackSound
import Sabrina.Strategy.Pipeline.Reference
import Sabrina.Procedures.Classification.CoupledClassifier
import Sabrina.Procedures.Classification.ExactClassifier
import Sabrina.Procedures.Classification.SaturationClassifier
import Sabrina.Semantics.OWL2.RealHierarchy
import Sabrina.Frontend.Preprocess.RealUnfold
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Procedures.Classification.Taxonomy

/-!
# Rule-aware classification is exact under the official semantics

On inputs with `real_semantics_certified` (`classifyCert`), every hierarchy the checked
classifier (`classifyWithRulesAt true`) returns for an output signature `NC` is exact for the
ontology with its DL-safe rules under `realDatatypeMap` and `realBuiltinSem`
(`classifyWithRulesAt_correct`, `HierarchyCorrectR`); so is every answer `classifyWithRulesV`
reports verified (`classifyWithRulesV_correct`), and every verified verdict of
`entailsWithRulesClassify` (`entailsWithRulesClassify_sound`).
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.ALC (InclusionVerdict)

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.Classification (ClassHierarchy HierarchyCorrect)

/-! ## 1. The specification -/

/-- A hierarchy over the classes `NC` is exact for `o` with `rules` under the official semantics:
    the consistency verdict, the unsatisfiable classes and the subsumptions. -/
def HierarchyCorrectR (N : List IRI) (o : Ontology) (rules : List SWRLRule) (NC : List IRI)
    (h : ClassHierarchy) : Prop :=
  (h.consistent = false → ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules) ∧
  (h.consistent = true →
    SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules ∧
    (∀ c, c ∈ h.unsatisfiable ↔
      c ∈ NC ∧ EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.subClassOf (.named c) (.named nothing)]) ∧
    (∀ a b, (a, b) ∈ h.subsumptions ↔
      a ∈ NC ∧ b ∈ NC ∧ EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.subClassOf (.named a) (.named b)]))

/-- The extra axioms the transfer needs: none, or one `a ⋢ b` witness over the output classes
    (with `owl:Nothing` for unsatisfiability). -/
def TransferExtra (NC : List IRI) (extra : List Axiom) : Prop :=
  extra = [] ∨ ∃ a b, extra = [subWitness a b] ∧ a ∈ NC ∧ (b ∈ NC ∨ b = nothing)

section Lowering

/-- The guard expression of a lowering: the guard class, or the nominal over the individuals. -/
def guardExprOf (N : List IRI) : Option IRI → ClassExpr
  | some g => .named g
  | none => .oneOf (N.map Individual.named)

/-- Every axiom of `axs` comes from the encoding of a rule of `rs`. -/
def FromEncodings (N : List IRI) (guard : ClassExpr) (rs : List SWRLRule) (axs : List Axiom) :
    Prop :=
  ∀ ax ∈ axs, ∃ r ∈ rs, ∃ fuel budget rAxs,
    encodeRuleSmartAuxWithGuard N guard fuel budget r = some rAxs ∧ ax ∈ rAxs

/-- Every rule of `rs` is lazy or encoded into `axs`. -/
def EncodedOrLazy (N : List IRI) (guard : ClassExpr) (rs lazy : List SWRLRule)
    (axs : List Axiom) : Prop :=
  ∀ r ∈ rs, r ∈ lazy ∨ ∃ fuel budget rAxs,
    encodeRuleSmartAuxWithGuard N guard fuel budget r = some rAxs ∧ ∀ ax ∈ rAxs, ax ∈ axs

/-- The guard of a lowering: a fresh guard class with its assertions, or none. -/
def GuardOK (o : Ontology) (N : List IRI) (rules0 : List SWRLRule) :
    Option IRI → List Axiom → Prop
  | some g, guardAxs => guardAxs = dlSafeGuardAssertions g N ∧ g ≠ thing ∧ g ≠ nothing ∧
      ontologyHasClass g o = false ∧ rulesHaveClass g rules0 = false
  | none, guardAxs => guardAxs = []

/-- The facts about one guarded lowering of `rules0` that the proofs use. -/
structure LoweringOK (o : Ontology) (N : List IRI) (rules0 : List SWRLRule) (guard? : Option IRI)
    (guardAxs encAxs : List Axiom) (lazy : List SWRLRule) (more : List (Axiom × SWRLRule)) :
    Prop where
  part : ∃ concrete static,
    (rules0.map fun r => (r, rollupLocalDataVars r)).partition
      (fun (_, r) => needsConcreteGrounding r) = (concrete, static) ∧
    groundConcreteRules o N concrete
      (static.flatMap fun (_, r) => headDataCandidates r) = .ok more ∧
    FromEncodings N (guardExprOf N guard?) (static.map Prod.snd) encAxs ∧
    EncodedOrLazy N (guardExprOf N guard?) (static.map Prod.snd) lazy encAxs ∧
    ∀ r ∈ lazy, r ∈ static.map Prod.snd
  guard : GuardOK o N rules0 guard? guardAxs

/-- The body atoms of the rules grounded concretely are covered. This part of
    `concreteGroundingExact` is enough for the lowering to be sound. -/
def concreteAtomsOK (rules : List SWRLRule) : Bool :=
  ((rules.map rollupLocalDataVars).filter needsConcreteGrounding).all (·.body.all SWRLAtom.concreteOK)

/-- Extra axioms that leave the concrete grounding's source properties alone. -/
def DataQuiet (P : List IRI) (extra : List Axiom) : Prop :=
  ∀ a ∈ extra, axiomDataOpen P a = false ∧
    (∀ q ∈ axiomDataValues a, P.contains q.1 = false) ∧
    ∀ e ∈ axiomDataEdges a, P.contains e.2 = false

end Lowering

section Cegar

/-- Extra axioms that mention no object property other than `owl:topObjectProperty`. -/
def ObjQuiet (extra : List Axiom) : Prop :=
  ∀ ax ∈ extra, ∀ s, s ≠ topObjectProperty → axiomHasObjProp s ax = false

/-- The active axioms of a CEGAR run hold wherever the lazy rules do. -/
def ActOK (N : List IRI) (lazy : List SWRLRule) (act : List Axiom) : Prop :=
  ∀ j : Interpretation realDatatypeMap,
    (∀ r ∈ lazy, satisfiesDLSafeRule realBuiltinSem N j r) → satisfies j act

/-- What the CEGAR proofs know about one run. -/
structure CegarCtx (o : Ontology) (N : List IRI) (rules : List SWRLRule) (NC : List IRI)
    (baseOnt : Ontology) (lazy : List SWRLRule) : Prop where
  low : ∃ g? guardAxs encAxs more, baseOnt = o ++ guardAxs ++ (encAxs ++ more.map Prod.fst) ∧
    LoweringOK o N (dropInertHeadObjPropRules o rules) g? guardAxs encAxs lazy more ∧
    ∀ g, g? = some g → g ∉ NC
  exact : concreteGroundingExact o (dropInertHeadObjPropRules o rules) = true
  lazyGround : rulesDataGround lazy = true

/-- A pair or class witnessed for the current CEGAR ontology. -/
def ProbeSat (curOnt : Ontology) (N : List IRI) (lazy : List SWRLRule) (a b : IRI) : Prop :=
  SatisfiableWithRules datatypeMap stdBuiltinSem N (curOnt ++ [subWitness a b]) lazy

/-- A collected model: its class and non-subsumption witnesses hold for the current ontology. -/
def GoodModel (curOnt : Ontology) (N : List IRI) (lazy : List SWRLRule) (m : SROIQDModel) : Prop :=
  (∀ a, a ≠ thing → a ≠ nothing → modelWitnessesClassSat m a = true →
    ProbeSat curOnt N lazy a nothing) ∧
  (∀ a b, a ≠ thing → a ≠ nothing → b ≠ thing → b ≠ nothing →
    modelWitnessesNonSub m a b = true → ProbeSat curOnt N lazy a b)

/-- Invariant for `CegarWitnessCache`: every cached class and non-subsumption pair is a sound
    witness for `curOnt` with `lazy`. -/
def CacheGood (curOnt : Ontology) (N : List IRI) (lazy : List SWRLRule)
    (cache : CegarWitnessCache) : Prop :=
  (∀ a, cache.sat.contains a = true → ProbeSat curOnt N lazy a nothing) ∧
  (∀ a b, cache.nonSub.contains (a, b) = true → ProbeSat curOnt N lazy a b)

end Cegar

end Sabrina.OWL2.SWRL
