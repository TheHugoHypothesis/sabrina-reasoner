import Sabrina.Calculi.Saturation.Horn.Canonical.PartialModel

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

/-! ### 8. Disjoint-Union TBox+ABox Partial-Model Verification (`checkCBDisjointPartialModel`)

Extends `checkCBPartialModel` to arbitrary consistent ontologies containing ABox assertions,
`ObjectOneOf`/`ObjectHasValue` nominals, `HasKey`, and datatype axioms (as long as the ontology
does not mention `owl:topObjectProperty` or `owl:topDataProperty`): given any model `I_base ⊨ o`
(certified by consistency of `o`), the disjoint union `I_base ⊕ restrictToSig(m, fs)` with all
named/anonymous individuals placed in `I_base` satisfies EVERY axiom of `o`. -/

def objPropNotTop (r : ObjectProperty) : Bool :=
  Profile.objPropIRI r != topObjectProperty

def exprNoTopProp : ClassExpr → Bool
  | .named _ | .oneOf _ => true
  | .complement c => exprNoTopProp c
  | .intersection a b | .union a b => exprNoTopProp a && exprNoTopProp b
  | .objectSome r c | .objectAll r c | .objectMin _ r c | .objectMax _ r c | .objectExact _ r c =>
    objPropNotTop r && exprNoTopProp c
  | .objectValue r _ | .objectSelf r => objPropNotTop r
  | .dataSome p _ | .dataAll p _ | .dataValue p _ | .dataMin _ p _ | .dataMax _ p _ | .dataExact _ p _ =>
    p != topDataProperty

def axiomNoTopProp : Axiom → Bool
  | .subClassOf a b => exprNoTopProp a && exprNoTopProp b
  | .equivalentClasses cs | .disjointClasses cs => cs.all exprNoTopProp
  | .disjointUnion _ cs => cs.all exprNoTopProp
  | .subObjectProperty r s => objPropNotTop r && objPropNotTop s
  | .subObjectPropertyChain rs s => rs.all objPropNotTop && objPropNotTop s
  | .equivalentObjectProperties rs | .disjointObjectProperties rs => rs.all objPropNotTop
  | .inverseObjectProperties r s => objPropNotTop r && objPropNotTop s
  | .objectPropertyDomain r c | .objectPropertyRange r c => objPropNotTop r && exprNoTopProp c
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r
  | .reflexiveObjectProperty r | .irreflexiveObjectProperty r
  | .symmetricObjectProperty r | .asymmetricObjectProperty r
  | .transitiveObjectProperty r => objPropNotTop r
  | .subDataProperty r s => r != topDataProperty && s != topDataProperty
  | .equivalentDataProperties rs | .disjointDataProperties rs => rs.all (· != topDataProperty)
  | .dataPropertyDomain p c => p != topDataProperty && exprNoTopProp c
  | .dataPropertyRange p _ | .functionalDataProperty p => p != topDataProperty
  | .datatypeDefinition _ _ => true
  | .hasKey c rs ds => exprNoTopProp c && rs.all objPropNotTop && ds.all (· != topDataProperty)
  | .sameIndividuals _ | .differentIndividuals _ => true
  | .classAssertion c _ => exprNoTopProp c
  | .objectAssertion r _ _ | .negativeObjectAssertion r _ _ => objPropNotTop r
  | .dataAssertion p _ _ | .negativeDataAssertion p _ _ => p != topDataProperty

def exprNoIndivData : ClassExpr → Bool
  | .named _ => true
  | .complement c => exprNoIndivData c
  | .intersection a b | .union a b => exprNoIndivData a && exprNoIndivData b
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
    exprNoIndivData c
  | .objectSelf _ => true
  | .oneOf _ | .objectValue _ _ | .dataSome _ _ | .dataAll _ _ | .dataValue _ _
  | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => false

def axiomNoIndivData : Axiom → Bool
  | .subClassOf a b => exprNoIndivData a && exprNoIndivData b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.all exprNoIndivData
  | .objectPropertyDomain _ c | .objectPropertyRange _ c => exprNoIndivData c
  | .subObjectProperty .. | .subObjectPropertyChain .. | .equivalentObjectProperties ..
  | .disjointObjectProperties .. | .inverseObjectProperties ..
  | .functionalObjectProperty .. | .inverseFunctionalObjectProperty ..
  | .reflexiveObjectProperty .. | .irreflexiveObjectProperty ..
  | .symmetricObjectProperty .. | .asymmetricObjectProperty ..
  | .transitiveObjectProperty .. => true
  | _ => false

mutual
  def isZeroOnRightFast (fs : ModuleExtraction.ModuleSig) : ClassExpr → Bool
    | .named c => c == nothing || (c != thing && !fs.hasCls c)
    | .complement c => isTopOnRightFast fs c
    | .intersection a b => isZeroOnRightFast fs a || isZeroOnRightFast fs b
    | .union a b => isZeroOnRightFast fs a && isZeroOnRightFast fs b
    | .oneOf _ => true
    | .objectSome r c => ModuleExtraction.isBotObjPropFast fs r || isZeroOnRightFast fs c
    | .objectAll _ _ => false
    | .objectValue r _ => objPropNotTop r
    | .objectSelf r => ModuleExtraction.isBotObjPropFast fs r
    | .objectMin n r c => decide (n > 0) && (ModuleExtraction.isBotObjPropFast fs r || isZeroOnRightFast fs c)
    | .objectMax _ _ _ => false
    | .objectExact n r c => decide (n > 0) && (ModuleExtraction.isBotObjPropFast fs r || isZeroOnRightFast fs c)
    | .dataSome p _ => p != topDataProperty
    | .dataAll _ _ => false
    | .dataValue p _ => p != topDataProperty
    | .dataMin n p _ => decide (n > 0) && (p != topDataProperty)
    | .dataMax _ _ _ => false
    | .dataExact n p _ => decide (n > 0) && (p != topDataProperty)

  def isTopOnRightFast (fs : ModuleExtraction.ModuleSig) : ClassExpr → Bool
    | .named c => c == thing
    | .complement c => isZeroOnRightFast fs c
    | .intersection a b => isTopOnRightFast fs a && isTopOnRightFast fs b
    | .union a b => isTopOnRightFast fs a || isTopOnRightFast fs b
    | .oneOf _ | .objectSome _ _ | .objectValue _ _ | .objectSelf _ | .objectExact _ _ _
    | .dataSome _ _ | .dataValue _ _ | .dataExact _ _ _ => false
    | .objectAll r c => ModuleExtraction.isBotObjPropFast fs r || isTopOnRightFast fs c
    | .objectMin n _ _ => n == 0
    | .objectMax _ r c => ModuleExtraction.isBotObjPropFast fs r || isZeroOnRightFast fs c
    | .dataAll p _ => p != topDataProperty
    | .dataMin n _ _ => n == 0
    | .dataMax _ p _ => p != topDataProperty
end

def isRightLocalAxiomFast (fs : ModuleExtraction.ModuleSig) : Axiom → Bool
  | .subClassOf a b => isZeroOnRightFast fs a || isTopOnRightFast fs b
  | .equivalentClasses cs => cs.all (isZeroOnRightFast fs) || cs.all (isTopOnRightFast fs)
  | .disjointClasses cs => Profile.atMostOne (fun c => !isZeroOnRightFast fs c) cs
  | .disjointUnion h cs => isZeroOnRightFast fs (.named h) && cs.all (isZeroOnRightFast fs)
  | .subObjectProperty r _ => ModuleExtraction.isBotObjPropFast fs r
  | .subObjectPropertyChain rs _ => !rs.isEmpty && rs.any (ModuleExtraction.isBotObjPropFast fs)
  | .equivalentObjectProperties rs => rs.all (ModuleExtraction.isBotObjPropFast fs)
  | .disjointObjectProperties rs => Profile.atMostOne (fun r => !ModuleExtraction.isBotObjPropFast fs r) rs
  | .inverseObjectProperties r s => ModuleExtraction.isBotObjPropFast fs r && ModuleExtraction.isBotObjPropFast fs s
  | .objectPropertyDomain r c | .objectPropertyRange r c =>
    ModuleExtraction.isBotObjPropFast fs r || isTopOnRightFast fs c
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r
  | .irreflexiveObjectProperty r | .symmetricObjectProperty r
  | .asymmetricObjectProperty r | .transitiveObjectProperty r => ModuleExtraction.isBotObjPropFast fs r
  | .reflexiveObjectProperty _ => false
  | .subDataProperty _ _ | .equivalentDataProperties _ | .disjointDataProperties _
  | .dataPropertyDomain _ _ | .dataPropertyRange _ _ | .functionalDataProperty _
  | .datatypeDefinition _ _ | .hasKey _ _ _ | .sameIndividuals _ | .differentIndividuals _
  | .classAssertion _ _ | .objectAssertion _ _ _ | .negativeObjectAssertion _ _ _
  | .dataAssertion _ _ _ | .negativeDataAssertion _ _ _ => true

/-- Parallel kernel-verified disjoint-union TBox+ABox partial-model checker:
    every axiom of `o` must avoid `owl:topObjectProperty`/`owl:topDataProperty`, and
    must either hold trivially on the right component (`isRightLocalAxiomFast fs ax`),
    or be an individual/data-free TBox/RBox axiom covered by `fs` and verified on `m`. -/
def checkCBDisjointPartialModel (o : Ontology) (m : CBCanonicalModel) (fs : ModuleExtraction.ModuleSig)
    (numWorkers : Nat := 8) : Bool :=
  let axArr := o.toArray
  checkAdjConsistent m numWorkers &&
  allRangePar axArr.size (fun idx =>
    match axArr[idx]? with
    | some ax =>
      axiomNoTopProp ax &&
      (isRightLocalAxiomFast fs ax ||
       (axiomNoIndivData ax && fs.coversSig (Profile.axiomSig ax) && checkCBAxiom m ax))
    | none => false) numWorkers

/-- Disjoint union `base ⊕ restrictToSig(m, fs)` placing all named/anonymous individuals
    in the `Sum.inl` (`base`) component and zero cross-component edges for non-top roles. -/
def disjointUnionInterp {dm : DatatypeMap} (base : Interpretation dm) (m : CBCanonicalModel)
    (hne : 0 < m.numNodes) (fs : ModuleExtraction.ModuleSig) : Interpretation dm where
  Object := Sum base.Object (Fin m.numNodes)
  objectNonempty := ⟨Sum.inr ⟨0, hne⟩⟩
  Data := base.Data
  dataNonempty := base.dataNonempty
  embedValue := base.embedValue
  embedValue_injective := base.embedValue_injective
  classes c
    | Sum.inl x => base.classes c x
    | Sum.inr y => (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig).classes c y
  objectProperties r
    | Sum.inl x, Sum.inl y => base.objectProperties r x y
    | Sum.inr x, Sum.inr y =>
      (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig).objectProperties r x y
    | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ => r = topObjectProperty
  dataProperties p
    | Sum.inl x, d => base.dataProperties p x d
    | Sum.inr _, _ => p = topDataProperty
  individuals a := Sum.inl (base.individuals a)
  datatypes := base.datatypes
  literalValue := base.literalValue
  lexicalAgreement := base.lexicalAgreement
  named
    | Sum.inl x => base.named x
    | Sum.inr _ => False
  namedIndividual a := base.namedIndividual a
  thingExt := by
    intro z; cases z with
    | inl x => exact base.thingExt x
    | inr y => exact (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig).thingExt y
  nothingExt := by
    intro z; cases z with
    | inl x => exact base.nothingExt x
    | inr y => exact (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig).nothingExt y
  topObjectExt := by
    intro z1 z2; cases z1 with
    | inl x => cases z2 with
      | inl y => exact base.topObjectExt x y
      | inr _ => rfl
    | inr x => cases z2 with
      | inl _ => rfl
      | inr y => exact (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig).topObjectExt x y
  bottomObjectExt := by
    intro z1 z2; cases z1 with
    | inl x => cases z2 with
      | inl y => exact base.bottomObjectExt x y
      | inr _ => simp [topObjectProperty, bottomObjectProperty]
    | inr x => cases z2 with
      | inl _ => simp [topObjectProperty, bottomObjectProperty]
      | inr y => exact (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig).bottomObjectExt x y
  topDataExt := by
    intro z d; cases z with
    | inl x => exact base.topDataExt x d
    | inr _ => rfl
  bottomDataExt := by
    intro z d; cases z with
    | inl x => exact base.bottomDataExt x d
    | inr _ => simp [topDataProperty, bottomDataProperty]
  literalDatatypeExt := base.literalDatatypeExt
  datatypeAgreement := base.datatypeAgreement

end Sabrina.OWL2.HornCB
