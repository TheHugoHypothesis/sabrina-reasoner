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

private theorem disjointUnion_dataHolds {dm : DatatypeMap} (base : Interpretation dm)
    (m : CBCanonicalModel) (hne : 0 < m.numNodes) (fs : ModuleExtraction.ModuleSig)
    (d : base.Data) (dr : DataRange) :
    dataHolds (disjointUnionInterp base m hne fs) d dr ↔ dataHolds base d dr := by
  induction dr with
  | datatype _ | oneOf _ | restriction _ _ => rfl
  | complement _ ih => exact not_congr ih
  | intersection _ _ ha hb => exact and_congr ha hb
  | union _ _ ha hb => exact or_congr ha hb

private theorem disjointUnion_obj_inl {dm : DatatypeMap} (base : Interpretation dm)
    (m : CBCanonicalModel) (hne : 0 < m.numNodes) (fs : ModuleExtraction.ModuleSig)
    {r : ObjectProperty} (hr : objPropNotTop r = true) (x : base.Object) :
    ∀ (z : Sum base.Object (Fin m.numNodes)),
      objectHolds (disjointUnionInterp base m hne fs) r (Sum.inl x) z ↔
        ∃ y, z = Sum.inl y ∧ objectHolds base r x y := by
  have hnt : Profile.objPropIRI r ≠ topObjectProperty := by
    simpa [objPropNotTop, bne_iff_ne] using hr
  intro z
  cases r with
  | named p | inverse p =>
    simp only [Profile.objPropIRI] at hnt
    cases z with
    | inl y => exact ⟨fun h => ⟨y, rfl, h⟩, fun ⟨_, he, h⟩ => Sum.inl.inj he ▸ h⟩
    | inr y => simp [objectHolds, disjointUnionInterp, hnt]

private theorem disjointUnion_obj_inr {dm : DatatypeMap} (base : Interpretation dm)
    (m : CBCanonicalModel) (hne : 0 < m.numNodes) (fs : ModuleExtraction.ModuleSig)
    {r : ObjectProperty} (hr : objPropNotTop r = true) (x : Fin m.numNodes) :
    ∀ (z : Sum base.Object (Fin m.numNodes)),
      objectHolds (disjointUnionInterp base m hne fs) r (Sum.inr x) z ↔
        ∃ y, z = Sum.inr y ∧
          objectHolds (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig) r x y := by
  have hnt : Profile.objPropIRI r ≠ topObjectProperty := by
    simpa [objPropNotTop, bne_iff_ne] using hr
  intro z
  cases r with
  | named p | inverse p =>
    simp only [Profile.objPropIRI] at hnt
    cases z with
    | inl y => simp [objectHolds, disjointUnionInterp, hnt]
    | inr y => exact ⟨fun h => ⟨y, rfl, h⟩, fun ⟨_, he, h⟩ => Sum.inr.inj he ▸ h⟩

private theorem atLeast_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {n : Nat} {P : β → Prop} {Q : α → Prop}
    (h1 : ∀ z, P z → ∃ y, z = f y ∧ Q y) (h2 : ∀ y, Q y → P (f y)) :
    AtLeast n P ↔ AtLeast n Q := by
  constructor
  · rintro ⟨zs, hlen, hnd, hp⟩
    have hex : ∀ z ∈ zs, ∃ y, z = f y ∧ Q y := fun z hz => h1 z (hp z hz)
    let g : {z // z ∈ zs} → α := fun z => Classical.choose (hex z.1 z.2)
    have hg : ∀ z : {z // z ∈ zs}, z.1 = f (g z) ∧ Q (g z) := fun z => Classical.choose_spec (hex z.1 z.2)
    let ys := zs.attach.map g
    refine ⟨ys, by simp [ys, hlen], ?_, ?_⟩
    · have hmap : ys.map f = zs := by
        simp only [ys, List.map_map]
        have hfg : f ∘ g = Subtype.val := by
          funext x; exact (hg x).1.symm
        rw [hfg]; simp
      have : (ys.map f).Nodup := hmap ▸ hnd
      exact nodup_of_map' f this
    · intro y hy
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      exact (hg z).2
  · rintro ⟨ys, hlen, hnd, hq⟩
    refine ⟨ys.map f, by simp [hlen], nodup_map_inj' hf hnd, ?_⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact h2 y (hq y hy)

private theorem atLeast_congr' {α : Type} {n : Nat} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    AtLeast n P ↔ AtLeast n Q :=
  ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun x hx => (h x).mp (hp x hx)⟩,
   fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun x hx => (h x).mpr (hp x hx)⟩⟩

private theorem disjointUnion_classHolds_inl {dm : DatatypeMap} (base : Interpretation dm)
    (m : CBCanonicalModel) (hne : 0 < m.numNodes) (fs : ModuleExtraction.ModuleSig) :
    ∀ (c : ClassExpr), exprNoTopProp c = true →
      ∀ (x : base.Object),
        classHolds (disjointUnionInterp base m hne fs) (Sum.inl x) c ↔ classHolds base x c
  | .named _, _, _ => Iff.rfl
  | .complement c, h, x => not_congr (disjointUnion_classHolds_inl base m hne fs c h x)
  | .intersection a b, h, x => by
    simp only [exprNoTopProp, Bool.and_eq_true] at h
    exact and_congr (disjointUnion_classHolds_inl base m hne fs a h.1 x)
                    (disjointUnion_classHolds_inl base m hne fs b h.2 x)
  | .union a b, h, x => by
    simp only [exprNoTopProp, Bool.and_eq_true] at h
    exact or_congr (disjointUnion_classHolds_inl base m hne fs a h.1 x)
                   (disjointUnion_classHolds_inl base m hne fs b h.2 x)
  | .oneOf inds, _, x => by
    simp only [classHolds, disjointUnionInterp]
    exact exists_congr fun a => and_congr_right fun _ => ⟨Sum.inl.inj, congrArg Sum.inl⟩
  | .objectSome r c, h, x => by
    simp only [exprNoTopProp, Bool.and_eq_true] at h
    simp only [classHolds]
    constructor
    · rintro ⟨z, hz, hc⟩
      obtain ⟨y, rfl, hry⟩ := (disjointUnion_obj_inl base m hne fs h.1 x z).mp hz
      exact ⟨y, hry, (disjointUnion_classHolds_inl base m hne fs c h.2 y).mp hc⟩
    · rintro ⟨y, hry, hc⟩
      exact ⟨Sum.inl y, (disjointUnion_obj_inl base m hne fs h.1 x (Sum.inl y)).mpr ⟨y, rfl, hry⟩,
        (disjointUnion_classHolds_inl base m hne fs c h.2 y).mpr hc⟩
  | .objectAll r c, h, x => by
    simp only [exprNoTopProp, Bool.and_eq_true] at h
    simp only [classHolds]
    constructor
    · intro hall y hry
      exact (disjointUnion_classHolds_inl base m hne fs c h.2 y).mp
        (hall (Sum.inl y) ((disjointUnion_obj_inl base m hne fs h.1 x (Sum.inl y)).mpr ⟨y, rfl, hry⟩))
    · intro hall z hz
      obtain ⟨y, rfl, hry⟩ := (disjointUnion_obj_inl base m hne fs h.1 x z).mp hz
      exact (disjointUnion_classHolds_inl base m hne fs c h.2 y).mpr (hall y hry)
  | .objectValue r a, h, x => by
    simp only [exprNoTopProp] at h
    change objectHolds (disjointUnionInterp base m hne fs) r (Sum.inl x) (Sum.inl (base.individuals a)) ↔
      objectHolds base r x (base.individuals a)
    rw [disjointUnion_obj_inl base m hne fs h x (Sum.inl (base.individuals a))]
    exact ⟨fun ⟨y, hy, hry⟩ => Sum.inl.inj hy ▸ hry, fun h' => ⟨base.individuals a, rfl, h'⟩⟩
  | .objectSelf r, h, x => by
    simp only [exprNoTopProp] at h
    simp only [classHolds, disjointUnion_obj_inl base m hne fs h x]
    exact ⟨fun ⟨y, hy, hry⟩ => Sum.inl.inj hy ▸ hry, fun h' => ⟨x, rfl, h'⟩⟩
  | .objectMin n r c, h, x => by
    simp only [exprNoTopProp, Bool.and_eq_true] at h
    exact atLeast_of_inj (fun _ _ e => Sum.inl.inj e)
      (fun z ⟨hz, hc⟩ => by
        obtain ⟨y, rfl, hry⟩ := (disjointUnion_obj_inl base m hne fs h.1 x z).mp hz
        exact ⟨y, rfl, hry, (disjointUnion_classHolds_inl base m hne fs c h.2 y).mp hc⟩)
      (fun y ⟨hry, hc⟩ =>
        ⟨(disjointUnion_obj_inl base m hne fs h.1 x (Sum.inl y)).mpr ⟨y, rfl, hry⟩,
         (disjointUnion_classHolds_inl base m hne fs c h.2 y).mpr hc⟩)
  | .objectMax n r c, h, x => by
    simp only [exprNoTopProp, Bool.and_eq_true] at h
    exact not_congr (atLeast_of_inj (fun _ _ e => Sum.inl.inj e)
      (fun z ⟨hz, hc⟩ => by
        obtain ⟨y, rfl, hry⟩ := (disjointUnion_obj_inl base m hne fs h.1 x z).mp hz
        exact ⟨y, rfl, hry, (disjointUnion_classHolds_inl base m hne fs c h.2 y).mp hc⟩)
      (fun y ⟨hry, hc⟩ =>
        ⟨(disjointUnion_obj_inl base m hne fs h.1 x (Sum.inl y)).mpr ⟨y, rfl, hry⟩,
         (disjointUnion_classHolds_inl base m hne fs c h.2 y).mpr hc⟩))
  | .objectExact n r c, h, x => by
    simp only [exprNoTopProp, Bool.and_eq_true] at h
    have h1 : ∀ k, AtLeast k (fun z => objectHolds (disjointUnionInterp base m hne fs) r (Sum.inl x) z ∧
        classHolds (disjointUnionInterp base m hne fs) z c) ↔
        AtLeast k (fun y => objectHolds base r x y ∧ classHolds base y c) :=
      fun k => atLeast_of_inj (n := k) (fun _ _ e => Sum.inl.inj e)
        (fun z ⟨hz, hc⟩ => by
          obtain ⟨y, rfl, hry⟩ := (disjointUnion_obj_inl base m hne fs h.1 x z).mp hz
          exact ⟨y, rfl, hry, (disjointUnion_classHolds_inl base m hne fs c h.2 y).mp hc⟩)
        (fun y ⟨hry, hc⟩ =>
          ⟨(disjointUnion_obj_inl base m hne fs h.1 x (Sum.inl y)).mpr ⟨y, rfl, hry⟩,
           (disjointUnion_classHolds_inl base m hne fs c h.2 y).mpr hc⟩)
    exact and_congr (h1 n) (not_congr (h1 (n + 1)))
  | .dataSome p dr, _, x =>
    exists_congr fun d => and_congr_right fun _ => disjointUnion_dataHolds base m hne fs d dr
  | .dataAll p dr, _, x =>
    forall_congr' fun d => imp_congr_right fun _ => disjointUnion_dataHolds base m hne fs d dr
  | .dataValue _ _, _, _ => Iff.rfl
  | .dataMin _ p dr, _, x =>
    atLeast_congr' fun d => and_congr_right fun _ => disjointUnion_dataHolds base m hne fs d dr
  | .dataMax _ p dr, _, x =>
    not_congr (atLeast_congr' fun d => and_congr_right fun _ => disjointUnion_dataHolds base m hne fs d dr)
  | .dataExact _ p dr, _, x =>
    and_congr
      (atLeast_congr' fun d => and_congr_right fun _ => disjointUnion_dataHolds base m hne fs d dr)
      (not_congr (atLeast_congr' fun d => and_congr_right fun _ => disjointUnion_dataHolds base m hne fs d dr))

private theorem disjointUnion_classHolds_inr {dm : DatatypeMap} (base : Interpretation dm)
    (m : CBCanonicalModel) (hne : 0 < m.numNodes) (fs : ModuleExtraction.ModuleSig) :
    ∀ (c : ClassExpr), exprNoTopProp c = true → exprNoIndivData c = true →
      ∀ (x : Fin m.numNodes),
        classHolds (disjointUnionInterp base m hne fs) (Sum.inr x) c ↔
          classHolds (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig) x c
  | .named _, _, _, _ => Iff.rfl
  | .complement c, ht, hi, x => not_congr (disjointUnion_classHolds_inr base m hne fs c ht hi x)
  | .intersection a b, ht, hi, x => by
    simp only [exprNoTopProp, exprNoIndivData, Bool.and_eq_true] at ht hi
    exact and_congr (disjointUnion_classHolds_inr base m hne fs a ht.1 hi.1 x)
                    (disjointUnion_classHolds_inr base m hne fs b ht.2 hi.2 x)
  | .union a b, ht, hi, x => by
    simp only [exprNoTopProp, exprNoIndivData, Bool.and_eq_true] at ht hi
    exact or_congr (disjointUnion_classHolds_inr base m hne fs a ht.1 hi.1 x)
                   (disjointUnion_classHolds_inr base m hne fs b ht.2 hi.2 x)
  | .objectSome r c, ht, hi, x => by
    simp only [exprNoTopProp, exprNoIndivData, Bool.and_eq_true] at ht hi
    simp only [classHolds]
    constructor
    · rintro ⟨z, hz, hc⟩
      obtain ⟨y, rfl, hry⟩ := (disjointUnion_obj_inr base m hne fs ht.1 x z).mp hz
      exact ⟨y, hry, (disjointUnion_classHolds_inr base m hne fs c ht.2 hi y).mp hc⟩
    · rintro ⟨y, hry, hc⟩
      exact ⟨Sum.inr y, (disjointUnion_obj_inr base m hne fs ht.1 x (Sum.inr y)).mpr ⟨y, rfl, hry⟩,
        (disjointUnion_classHolds_inr base m hne fs c ht.2 hi y).mpr hc⟩
  | .objectAll r c, ht, hi, x => by
    simp only [exprNoTopProp, exprNoIndivData, Bool.and_eq_true] at ht hi
    simp only [classHolds]
    constructor
    · intro hall y hry
      exact (disjointUnion_classHolds_inr base m hne fs c ht.2 hi y).mp
        (hall (Sum.inr y) ((disjointUnion_obj_inr base m hne fs ht.1 x (Sum.inr y)).mpr ⟨y, rfl, hry⟩))
    · intro hall z hz
      obtain ⟨y, rfl, hry⟩ := (disjointUnion_obj_inr base m hne fs ht.1 x z).mp hz
      exact (disjointUnion_classHolds_inr base m hne fs c ht.2 hi y).mpr (hall y hry)
  | .objectSelf r, ht, _, x => by
    simp only [exprNoTopProp] at ht
    simp only [classHolds, disjointUnion_obj_inr base m hne fs ht x]
    exact ⟨fun ⟨y, hy, hry⟩ => Sum.inr.inj hy ▸ hry, fun h' => ⟨x, rfl, h'⟩⟩
  | .objectMin n r c, ht, hi, x => by
    simp only [exprNoTopProp, exprNoIndivData, Bool.and_eq_true] at ht hi
    exact atLeast_of_inj (fun _ _ e => Sum.inr.inj e)
      (fun z ⟨hz, hc⟩ => by
        obtain ⟨y, rfl, hry⟩ := (disjointUnion_obj_inr base m hne fs ht.1 x z).mp hz
        exact ⟨y, rfl, hry, (disjointUnion_classHolds_inr base m hne fs c ht.2 hi y).mp hc⟩)
      (fun y ⟨hry, hc⟩ =>
        ⟨(disjointUnion_obj_inr base m hne fs ht.1 x (Sum.inr y)).mpr ⟨y, rfl, hry⟩,
         (disjointUnion_classHolds_inr base m hne fs c ht.2 hi y).mpr hc⟩)
  | .objectMax n r c, ht, hi, x => by
    simp only [exprNoTopProp, exprNoIndivData, Bool.and_eq_true] at ht hi
    exact not_congr (atLeast_of_inj (fun _ _ e => Sum.inr.inj e)
      (fun z ⟨hz, hc⟩ => by
        obtain ⟨y, rfl, hry⟩ := (disjointUnion_obj_inr base m hne fs ht.1 x z).mp hz
        exact ⟨y, rfl, hry, (disjointUnion_classHolds_inr base m hne fs c ht.2 hi y).mp hc⟩)
      (fun y ⟨hry, hc⟩ =>
        ⟨(disjointUnion_obj_inr base m hne fs ht.1 x (Sum.inr y)).mpr ⟨y, rfl, hry⟩,
         (disjointUnion_classHolds_inr base m hne fs c ht.2 hi y).mpr hc⟩))
  | .objectExact n r c, ht, hi, x => by
    simp only [exprNoTopProp, exprNoIndivData, Bool.and_eq_true] at ht hi
    have h1 : ∀ k, AtLeast k (fun z => objectHolds (disjointUnionInterp base m hne fs) r (Sum.inr x) z ∧
        classHolds (disjointUnionInterp base m hne fs) z c) ↔
        AtLeast k (fun y =>
          objectHolds (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig) r x y ∧
          classHolds (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig) y c) :=
      fun k => atLeast_of_inj (n := k) (fun _ _ e => Sum.inr.inj e)
        (fun z ⟨hz, hc⟩ => by
          obtain ⟨y, rfl, hry⟩ := (disjointUnion_obj_inr base m hne fs ht.1 x z).mp hz
          exact ⟨y, rfl, hry, (disjointUnion_classHolds_inr base m hne fs c ht.2 hi y).mp hc⟩)
        (fun y ⟨hry, hc⟩ =>
          ⟨(disjointUnion_obj_inr base m hne fs ht.1 x (Sum.inr y)).mpr ⟨y, rfl, hry⟩,
           (disjointUnion_classHolds_inr base m hne fs c ht.2 hi y).mpr hc⟩)
    exact and_congr (h1 n) (not_congr (h1 (n + 1)))
  | .oneOf _, _, hi, _ | .objectValue _ _, _, hi, _ | .dataSome _ _, _, hi, _
  | .dataAll _ _, _, hi, _ | .dataValue _ _, _, hi, _ | .dataMin _ _ _, _, hi, _
  | .dataMax _ _ _, _, hi, _ | .dataExact _ _ _, _, hi, _ => by cases hi

private theorem disjointUnion_botObj_inr {dm : DatatypeMap} (base : Interpretation dm)
    (m : CBCanonicalModel) (hne : 0 < m.numNodes) (fs : ModuleExtraction.ModuleSig)
    {r : ObjectProperty} (hb : ModuleExtraction.isBotObjPropFast fs r = true)
    (x : Fin m.numNodes) (z : Sum base.Object (Fin m.numNodes)) :
    ¬ objectHolds (disjointUnionInterp base m hne fs) r (Sum.inr x) z := by
  have hb' : Profile.objPropIRI r = bottomObjectProperty ∨
      (Profile.objPropIRI r ≠ topObjectProperty ∧ fs.toSig.hasObj (Profile.objPropIRI r) = false) := by
    simp only [ModuleExtraction.isBotObjPropFast, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, bne_iff_ne, Bool.not_eq_true', ModuleExtraction.ModuleSig.hasObj_eq] at hb
    exact hb
  have hnt : objPropNotTop r = true := by
    simp only [objPropNotTop, bne_iff_ne]
    rcases hb' with hbot | ⟨hnt', _⟩
    · rw [hbot]; decide
    · exact hnt'
  intro hxy
  obtain ⟨y, rfl, hry⟩ := (disjointUnion_obj_inr base m hne fs hnt x z).mp hxy
  cases r with
  | named p | inverse p =>
    simp only [Profile.objPropIRI] at hb'
    simp only [objectHolds, Profile.restrictToSig] at hry
    rcases hb' with rfl | ⟨hnt', hnf⟩
    · simp [topObjectProperty, bottomObjectProperty] at hry
    · by_cases hbot : p = bottomObjectProperty
      · simp [hbot, topObjectProperty, bottomObjectProperty] at hry
      · simp [hnt', hbot, hnf] at hry

private theorem isZeroTopOnRight_sound {dm : DatatypeMap} (base : Interpretation dm)
    (m : CBCanonicalModel) (hne : 0 < m.numNodes) (fs : ModuleExtraction.ModuleSig) :
    ∀ (c : ClassExpr), exprNoTopProp c = true →
      (∀ y : Fin m.numNodes, isZeroOnRightFast fs c = true →
        ¬ classHolds (disjointUnionInterp base m hne fs) (Sum.inr y) c) ∧
      (∀ y : Fin m.numNodes, isTopOnRightFast fs c = true →
        classHolds (disjointUnionInterp base m hne fs) (Sum.inr y) c)
  | .named cn, _ => by
    constructor
    · intro y hz hc
      simp only [isZeroOnRightFast, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        bne_iff_ne, Bool.not_eq_true'] at hz
      simp only [classHolds, disjointUnionInterp, Profile.restrictToSig] at hc
      rcases hz with rfl | ⟨hnt, hnf⟩
      · simp [thing, nothing] at hc
      · rw [ModuleExtraction.ModuleSig.hasCls_eq] at hnf
        by_cases hcn : cn = nothing
        · simp [hcn, thing, nothing] at hc
        · simp [hnt, hcn, hnf] at hc
    · intro y ht
      simp only [isTopOnRightFast, beq_iff_eq] at ht
      subst ht; simp [classHolds, disjointUnionInterp, Profile.restrictToSig]
  | .complement c, h => by
    have ih := isZeroTopOnRight_sound base m hne fs c h
    exact ⟨fun y hz hc => hc (ih.2 y hz), fun y ht => ih.1 y ht⟩
  | .intersection a b, h => by
    simp only [exprNoTopProp, Bool.and_eq_true] at h
    have iha := isZeroTopOnRight_sound base m hne fs a h.1
    have ihb := isZeroTopOnRight_sound base m hne fs b h.2
    refine ⟨fun y hz ⟨ha, hb⟩ => ?_, fun y ht => ?_⟩
    · simp only [isZeroOnRightFast, Bool.or_eq_true] at hz
      exact hz.elim (fun h1 => iha.1 y h1 ha) (fun h2 => ihb.1 y h2 hb)
    · simp only [isTopOnRightFast, Bool.and_eq_true] at ht
      exact ⟨iha.2 y ht.1, ihb.2 y ht.2⟩
  | .union a b, h => by
    simp only [exprNoTopProp, Bool.and_eq_true] at h
    have iha := isZeroTopOnRight_sound base m hne fs a h.1
    have ihb := isZeroTopOnRight_sound base m hne fs b h.2
    refine ⟨fun y hz hdisj => ?_, fun y ht => ?_⟩
    · simp only [isZeroOnRightFast, Bool.and_eq_true] at hz
      exact hdisj.elim (iha.1 y hz.1) (ihb.1 y hz.2)
    · simp only [isTopOnRightFast, Bool.or_eq_true] at ht
      exact ht.elim (Or.inl ∘ iha.2 y) (Or.inr ∘ ihb.2 y)
  | .oneOf inds, _ =>
    ⟨fun y _ ⟨a, _, heq⟩ => by simp [disjointUnionInterp] at heq, fun _ ht => by cases ht⟩
  | .objectSome r c, h => by
    simp only [exprNoTopProp, Bool.and_eq_true] at h
    have ih := isZeroTopOnRight_sound base m hne fs c h.2
    refine ⟨fun y hz ⟨z, hrz, hcz⟩ => ?_, fun _ ht => by cases ht⟩
    simp only [isZeroOnRightFast, Bool.or_eq_true] at hz
    rcases hz with hrb | hcb
    · exact disjointUnion_botObj_inr base m hne fs hrb y z hrz
    · obtain ⟨w, rfl, _⟩ := (disjointUnion_obj_inr base m hne fs h.1 y z).mp hrz
      exact ih.1 w hcb hcz
  | .objectAll r c, h => by
    simp only [exprNoTopProp, Bool.and_eq_true] at h
    have ih := isZeroTopOnRight_sound base m hne fs c h.2
    refine ⟨fun _ hz => (by cases hz), fun y ht z hrz => ?_⟩
    simp only [isTopOnRightFast, Bool.or_eq_true] at ht
    rcases ht with hrb | hct
    · exact absurd hrz (disjointUnion_botObj_inr base m hne fs hrb y z)
    · obtain ⟨w, rfl, _⟩ := (disjointUnion_obj_inr base m hne fs h.1 y z).mp hrz
      exact ih.2 w hct
  | .objectValue r a, h => by
    refine ⟨fun y _ hrv => ?_, fun _ ht => by cases ht⟩
    obtain ⟨w, heq, _⟩ := (disjointUnion_obj_inr base m hne fs h y (Sum.inl (base.individuals a))).mp hrv
    cases heq
  | .objectSelf r, h =>
    ⟨fun y hz hrr => disjointUnion_botObj_inr base m hne fs hz y (Sum.inr y) hrr, fun _ ht => by cases ht⟩
  | .objectMin n r c, h => by
    simp only [exprNoTopProp, Bool.and_eq_true] at h
    have ih := isZeroTopOnRight_sound base m hne fs c h.2
    refine ⟨fun y hz ⟨zs, hlen, _, hp⟩ => ?_, fun y ht => ?_⟩
    · simp only [isZeroOnRightFast, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hz
      cases zs with
      | nil => simp at hlen; omega
      | cons z _ =>
        have ⟨hrz, hcz⟩ := hp z (List.mem_cons_self ..)
        rcases hz.2 with hrb | hcb
        · exact disjointUnion_botObj_inr base m hne fs hrb y z hrz
        · obtain ⟨w, rfl, _⟩ := (disjointUnion_obj_inr base m hne fs h.1 y z).mp hrz
          exact ih.1 w hcb hcz
    · simp only [isTopOnRightFast, beq_iff_eq] at ht; subst ht
      exact ⟨[], rfl, List.Pairwise.nil, fun _ hm => nomatch hm⟩
  | .objectMax n r c, h => by
    simp only [exprNoTopProp, Bool.and_eq_true] at h
    have ih := isZeroTopOnRight_sound base m hne fs c h.2
    refine ⟨fun _ hz => (by cases hz), fun y ht ⟨zs, hlen, _, hp⟩ => ?_⟩
    simp only [isTopOnRightFast, Bool.or_eq_true] at ht
    cases zs with
    | nil => simp at hlen
    | cons z _ =>
      have ⟨hrz, hcz⟩ := hp z (List.mem_cons_self ..)
      rcases ht with hrb | hcb
      · exact disjointUnion_botObj_inr base m hne fs hrb y z hrz
      · obtain ⟨w, rfl, _⟩ := (disjointUnion_obj_inr base m hne fs h.1 y z).mp hrz
        exact ih.1 w hcb hcz
  | .objectExact n r c, h => by
    simp only [exprNoTopProp, Bool.and_eq_true] at h
    have ih := isZeroTopOnRight_sound base m hne fs c h.2
    refine ⟨fun y hz ⟨⟨zs, hlen, _, hp⟩, _⟩ => ?_, fun _ ht => by cases ht⟩
    simp only [isZeroOnRightFast, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hz
    cases zs with
    | nil => simp at hlen; omega
    | cons z _ =>
      have ⟨hrz, hcz⟩ := hp z (List.mem_cons_self ..)
      rcases hz.2 with hrb | hcb
      · exact disjointUnion_botObj_inr base m hne fs hrb y z hrz
      · obtain ⟨w, rfl, _⟩ := (disjointUnion_obj_inr base m hne fs h.1 y z).mp hrz
        exact ih.1 w hcb hcz
  | .dataSome p _, h => by
    have hnt : p ≠ topDataProperty := by simpa [exprNoTopProp, bne_iff_ne] using h
    exact ⟨fun y _ ⟨_, hd, _⟩ => hnt hd, fun _ ht => by cases ht⟩
  | .dataAll p _, h => by
    have hnt : p ≠ topDataProperty := by simpa [exprNoTopProp, bne_iff_ne] using h
    exact ⟨fun _ hz => (by cases hz), fun y _ _ hd => absurd hd hnt⟩
  | .dataValue p _, h => by
    have hnt : p ≠ topDataProperty := by simpa [exprNoTopProp, bne_iff_ne] using h
    exact ⟨fun y _ hd => hnt hd, fun _ ht => by cases ht⟩
  | .dataMin n p _, h => by
    have hnt : p ≠ topDataProperty := by simpa [exprNoTopProp, bne_iff_ne] using h
    refine ⟨fun y hz ⟨ds, hlen, _, hp⟩ => ?_, fun y ht => ?_⟩
    · simp only [isZeroOnRightFast, Bool.and_eq_true, decide_eq_true_eq] at hz
      cases ds with
      | nil => simp at hlen; omega
      | cons d _ => exact hnt (hp d (List.mem_cons_self ..)).1
    · simp only [isTopOnRightFast, beq_iff_eq] at ht; subst ht
      exact ⟨[], rfl, List.Pairwise.nil, fun _ hm => nomatch hm⟩
  | .dataMax _ p _, h => by
    have hnt : p ≠ topDataProperty := by simpa [exprNoTopProp, bne_iff_ne] using h
    refine ⟨fun _ hz => (by cases hz), fun y _ ⟨ds, hlen, _, hp⟩ => ?_⟩
    cases ds with
    | nil => simp at hlen
    | cons d _ => exact hnt (hp d (List.mem_cons_self ..)).1
  | .dataExact n p _, h => by
    have hnt : p ≠ topDataProperty := by simpa [exprNoTopProp, bne_iff_ne] using h
    refine ⟨fun y hz ⟨⟨ds, hlen, _, hp⟩, _⟩ => ?_, fun _ ht => by cases ht⟩
    simp only [isZeroOnRightFast, Bool.and_eq_true, decide_eq_true_eq] at hz
    cases ds with
    | nil => simp at hlen; omega
    | cons d _ => exact hnt (hp d (List.mem_cons_self ..)).1

private theorem disjointUnion_rolePath_inl {dm : DatatypeMap} (base : Interpretation dm)
    (m : CBCanonicalModel) (hne : 0 < m.numNodes) (fs : ModuleExtraction.ModuleSig) :
    ∀ (rs : List ObjectProperty), rs.all objPropNotTop = true →
      ∀ (x : base.Object) (z : Sum base.Object (Fin m.numNodes)),
        rolePath (disjointUnionInterp base m hne fs) rs (Sum.inl x) z ↔
          ∃ y, z = Sum.inl y ∧ rolePath base rs x y
  | [], _, x, z => by
    cases z with
    | inl y => exact ⟨fun h => ⟨y, rfl, Sum.inl.inj h⟩, fun ⟨_, he, h⟩ => Sum.inl.inj he ▸ congrArg Sum.inl h⟩
    | inr y => simp [rolePath]
  | r :: rs, h, x, z => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    constructor
    · rintro ⟨mid, hr, hrest⟩
      obtain ⟨m0, rfl, hrm⟩ := (disjointUnion_obj_inl base m hne fs h.1 x mid).mp hr
      obtain ⟨y, rfl, hy⟩ := (disjointUnion_rolePath_inl base m hne fs rs h.2 m0 z).mp hrest
      exact ⟨y, rfl, m0, hrm, hy⟩
    · rintro ⟨y, rfl, m0, hrm, hy⟩
      exact ⟨Sum.inl m0, (disjointUnion_obj_inl base m hne fs h.1 x (Sum.inl m0)).mpr ⟨m0, rfl, hrm⟩,
        (disjointUnion_rolePath_inl base m hne fs rs h.2 m0 (Sum.inl y)).mpr ⟨y, rfl, hy⟩⟩

private theorem disjointUnion_rolePath_inr {dm : DatatypeMap} (base : Interpretation dm)
    (m : CBCanonicalModel) (hne : 0 < m.numNodes) (fs : ModuleExtraction.ModuleSig) :
    ∀ (rs : List ObjectProperty), rs.all objPropNotTop = true →
      ∀ (x : Fin m.numNodes) (z : Sum base.Object (Fin m.numNodes)),
        rolePath (disjointUnionInterp base m hne fs) rs (Sum.inr x) z ↔
          ∃ y, z = Sum.inr y ∧
            rolePath (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig) rs x y
  | [], _, x, z => by
    cases z with
    | inl y => simp [rolePath]
    | inr y => exact ⟨fun h => ⟨y, rfl, Sum.inr.inj h⟩, fun ⟨_, he, h⟩ => Sum.inr.inj he ▸ congrArg Sum.inr h⟩
  | r :: rs, h, x, z => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    constructor
    · rintro ⟨mid, hr, hrest⟩
      obtain ⟨m0, rfl, hrm⟩ := (disjointUnion_obj_inr base m hne fs h.1 x mid).mp hr
      obtain ⟨y, rfl, hy⟩ := (disjointUnion_rolePath_inr base m hne fs rs h.2 m0 z).mp hrest
      exact ⟨y, rfl, m0, hrm, hy⟩
    · rintro ⟨y, rfl, m0, hrm, hy⟩
      exact ⟨Sum.inr m0, (disjointUnion_obj_inr base m hne fs h.1 x (Sum.inr m0)).mpr ⟨m0, rfl, hrm⟩,
        (disjointUnion_rolePath_inr base m hne fs rs h.2 m0 (Sum.inr y)).mpr ⟨y, rfl, hy⟩⟩

private theorem disjointUnion_rolePath_bot_inr {dm : DatatypeMap} (base : Interpretation dm)
    (m : CBCanonicalModel) (hne : 0 < m.numNodes) (fs : ModuleExtraction.ModuleSig) :
    ∀ (rs : List ObjectProperty), rs.all objPropNotTop = true →
      rs.any (ModuleExtraction.isBotObjPropFast fs) = true →
      ∀ (x : Fin m.numNodes) (z : Sum base.Object (Fin m.numNodes)),
        ¬ rolePath (disjointUnionInterp base m hne fs) rs (Sum.inr x) z
  | [], _, hany, _, _ => by simp at hany
  | r :: rs, hnt, hany, x, z => by
    simp only [List.all_cons, Bool.and_eq_true] at hnt
    simp only [List.any_cons, Bool.or_eq_true] at hany
    rintro ⟨mid, hrm, hrest⟩
    rcases hany with hrb | hrestb
    · exact disjointUnion_botObj_inr base m hne fs hrb x mid hrm
    · obtain ⟨m0, rfl, _⟩ := (disjointUnion_obj_inr base m hne fs hnt.1 x mid).mp hrm
      exact disjointUnion_rolePath_bot_inr base m hne fs rs hnt.2 hrestb m0 z hrest

private theorem disjointUnion_pairwise_atMostOne {α : Type} {P : α → Prop} {f : α → Bool}
    (hf : ∀ x, f x = true → ¬ P x) :
    ∀ {xs : List α}, Profile.atMostOne (fun x => !f x) xs = true →
      xs.Pairwise (fun a b => ¬ (P a ∧ P b))
  | [], _ => List.Pairwise.nil
  | x :: tl, h => by
    simp only [Profile.atMostOne] at h
    cases hfx : f x with
    | true =>
      simp only [hfx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      exact List.pairwise_cons.mpr ⟨fun _ _ ⟨hx, _⟩ => hf x hfx hx,
        disjointUnion_pairwise_atMostOne hf h⟩
    | false =>
      simp only [hfx, Bool.not_false, ↓reduceIte, List.all_eq_true, Bool.not_not] at h
      refine List.pairwise_cons.mpr ⟨fun y hy ⟨_, hyP⟩ => hf y (h y hy) hyP, ?_⟩
      exact pairwise_of_all_not (fun y hy => hf y (h y hy))

theorem disjointUnion_axiom_rightLocal {dm : DatatypeMap} (base : Interpretation dm)
    (m : CBCanonicalModel) (hne : 0 < m.numNodes) (fs : ModuleExtraction.ModuleSig)
    {ax : Axiom} (hnt : axiomNoTopProp ax = true) (hloc : isRightLocalAxiomFast fs ax = true)
    (hbase : axiomHolds base ax) :
    axiomHolds (disjointUnionInterp base m hne fs) ax := by
  let U := disjointUnionInterp base m hne fs
  cases ax with
  | subClassOf a b =>
    simp only [axiomNoTopProp, Bool.and_eq_true] at hnt
    simp only [isRightLocalAxiomFast, Bool.or_eq_true] at hloc
    intro z hz
    cases z with
    | inl x =>
      exact (disjointUnion_classHolds_inl base m hne fs b hnt.2 x).mpr
        (hbase x ((disjointUnion_classHolds_inl base m hne fs a hnt.1 x).mp hz))
    | inr y =>
      rcases hloc with hza | htb
      · exact absurd hz ((isZeroTopOnRight_sound base m hne fs a hnt.1).1 y hza)
      · exact (isZeroTopOnRight_sound base m hne fs b hnt.2).2 y htb
  | equivalentClasses cs =>
    simp only [axiomNoTopProp, List.all_eq_true] at hnt
    simp only [isRightLocalAxiomFast, Bool.or_eq_true, List.all_eq_true] at hloc
    intro a ha b hb z
    cases z with
    | inl x =>
      exact (disjointUnion_classHolds_inl base m hne fs a (hnt a ha) x).trans
        ((hbase a ha b hb x).trans (disjointUnion_classHolds_inl base m hne fs b (hnt b hb) x).symm)
    | inr y =>
      rcases hloc with hzero | htop
      · exact ⟨fun h => absurd h ((isZeroTopOnRight_sound base m hne fs a (hnt a ha)).1 y (hzero a ha)),
               fun h => absurd h ((isZeroTopOnRight_sound base m hne fs b (hnt b hb)).1 y (hzero b hb))⟩
      · exact ⟨fun _ => (isZeroTopOnRight_sound base m hne fs b (hnt b hb)).2 y (htop b hb),
               fun _ => (isZeroTopOnRight_sound base m hne fs a (hnt a ha)).2 y (htop a ha)⟩
  | disjointClasses cs =>
    simp only [axiomNoTopProp, List.all_eq_true] at hnt
    simp only [isRightLocalAxiomFast] at hloc
    have hpwR : ∀ y : Fin m.numNodes,
        cs.Pairwise (fun a b => ¬ (classHolds U (Sum.inr y) a ∧ classHolds U (Sum.inr y) b)) := by
      intro y
      have : ∀ (ls : List ClassExpr), (∀ c ∈ ls, exprNoTopProp c = true) →
          Profile.atMostOne (fun c => !isZeroOnRightFast fs c) ls = true →
          ls.Pairwise (fun a b => ¬ (classHolds U (Sum.inr y) a ∧ classHolds U (Sum.inr y) b)) := by
        intro ls hls hat
        induction ls with
        | nil => exact List.Pairwise.nil
        | cons c tl ih =>
          simp only [Profile.atMostOne] at hat
          cases hc : isZeroOnRightFast fs c with
          | true =>
            simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hat
            exact List.pairwise_cons.mpr
              ⟨fun _ _ ⟨hcy, _⟩ => (isZeroTopOnRight_sound base m hne fs c (hls c (List.mem_cons_self ..))).1 y hc hcy,
               ih (fun d hd => hls d (List.mem_cons_of_mem _ hd)) hat⟩
          | false =>
            simp only [hc, Bool.not_false, ↓reduceIte, List.all_eq_true, Bool.not_not] at hat
            have hnone : ∀ d ∈ tl, ¬ classHolds U (Sum.inr y) d := fun d hd =>
              (isZeroTopOnRight_sound base m hne fs d (hls d (List.mem_cons_of_mem _ hd))).1 y (hat d hd)
            exact List.pairwise_cons.mpr ⟨fun d hd ⟨_, hdy⟩ => hnone d hd hdy, pairwise_of_all_not hnone⟩
      exact this cs hnt hloc
    clear hloc
    revert hbase hnt hpwR
    induction cs with
    | nil => intro _ _ _; exact List.Pairwise.nil
    | cons a tl ih =>
      intro hbase hnt hpwR
      refine List.pairwise_cons.mpr ⟨fun b hb z ⟨hza, hzb⟩ => ?_,
        ih (List.pairwise_cons.mp hbase).2 (fun c hc => hnt c (List.mem_cons_of_mem _ hc))
           (fun y => (List.pairwise_cons.mp (hpwR y)).2)⟩
      cases z with
      | inl x =>
        exact (List.pairwise_cons.mp hbase).1 b hb x
          ⟨(disjointUnion_classHolds_inl base m hne fs a (hnt a (List.mem_cons_self ..)) x).mp hza,
           (disjointUnion_classHolds_inl base m hne fs b (hnt b (List.mem_cons_of_mem _ hb)) x).mp hzb⟩
      | inr y =>
        exact (List.pairwise_cons.mp (hpwR y)).1 b hb ⟨hza, hzb⟩
  | disjointUnion h cs =>
    simp only [axiomNoTopProp, List.all_eq_true] at hnt
    simp only [isRightLocalAxiomFast, Bool.and_eq_true, List.all_eq_true] at hloc
    refine ⟨fun z => ?_, ?_⟩
    · cases z with
      | inl x =>
        have h1 := hbase.1 x
        exact h1.trans (exists_congr fun c => and_congr_right fun hc =>
          (disjointUnion_classHolds_inl base m hne fs c (hnt c hc) x).symm)
      | inr y =>
        constructor
        · intro hh
          exact absurd hh ((isZeroTopOnRight_sound base m hne fs (.named h) rfl).1 y hloc.1)
        · rintro ⟨c, hc, hcy⟩
          exact absurd hcy ((isZeroTopOnRight_sound base m hne fs c (hnt c hc)).1 y (hloc.2 c hc))
    · have hpwBase := hbase.2
      have hlocCs := hloc.2
      clear hbase hloc
      revert hnt hpwBase hlocCs
      induction cs with
      | nil => intro _ _ _; exact List.Pairwise.nil
      | cons a tl ih =>
        intro hnt hpwBase hlocCs
        refine List.pairwise_cons.mpr ⟨fun b hb z ⟨hza, hzb⟩ => ?_,
          ih (fun c hc => hnt c (List.mem_cons_of_mem _ hc))
             (List.pairwise_cons.mp hpwBase).2 (fun c hc => hlocCs c (List.mem_cons_of_mem _ hc))⟩
        cases z with
        | inl x =>
          exact (List.pairwise_cons.mp hpwBase).1 b hb x
            ⟨(disjointUnion_classHolds_inl base m hne fs a (hnt a (List.mem_cons_self ..)) x).mp hza,
             (disjointUnion_classHolds_inl base m hne fs b (hnt b (List.mem_cons_of_mem _ hb)) x).mp hzb⟩
        | inr y =>
          exact (isZeroTopOnRight_sound base m hne fs a (hnt a (List.mem_cons_self ..))).1 y
            (hlocCs a (List.mem_cons_self ..)) hza
  | subObjectProperty r s =>
    simp only [axiomNoTopProp, Bool.and_eq_true] at hnt
    simp only [isRightLocalAxiomFast] at hloc
    intro z1 z2 hr
    cases z1 with
    | inl x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt.1 x z2).mp hr
      exact (disjointUnion_obj_inl base m hne fs hnt.2 x (Sum.inl y)).mpr ⟨y, rfl, hbase x y hxy⟩
    | inr x => exact absurd hr (disjointUnion_botObj_inr base m hne fs hloc x z2)
  | subObjectPropertyChain rs s =>
    simp only [axiomNoTopProp, Bool.and_eq_true] at hnt
    simp only [isRightLocalAxiomFast, Bool.and_eq_true] at hloc
    intro z1 z2 hpath
    cases z1 with
    | inl x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_rolePath_inl base m hne fs rs hnt.1 x z2).mp hpath
      exact (disjointUnion_obj_inl base m hne fs hnt.2 x (Sum.inl y)).mpr ⟨y, rfl, hbase x y hxy⟩
    | inr x => exact absurd hpath (disjointUnion_rolePath_bot_inr base m hne fs rs hnt.1 hloc.2 x z2)
  | equivalentObjectProperties rs =>
    simp only [axiomNoTopProp, List.all_eq_true] at hnt
    simp only [isRightLocalAxiomFast, List.all_eq_true] at hloc
    intro r hr s hs z1 z2
    cases z1 with
    | inl x =>
      rw [disjointUnion_obj_inl base m hne fs (hnt r hr) x z2,
          disjointUnion_obj_inl base m hne fs (hnt s hs) x z2]
      exact exists_congr fun y => and_congr_right fun _ => hbase r hr s hs x y
    | inr x =>
      exact ⟨fun h => absurd h (disjointUnion_botObj_inr base m hne fs (hloc r hr) x z2),
             fun h => absurd h (disjointUnion_botObj_inr base m hne fs (hloc s hs) x z2)⟩
  | disjointObjectProperties rs =>
    simp only [axiomNoTopProp, List.all_eq_true] at hnt
    simp only [isRightLocalAxiomFast] at hloc
    have hpwR : ∀ (x : Fin m.numNodes) (z : Sum base.Object (Fin m.numNodes)),
        rs.Pairwise (fun r s => ¬ (objectHolds U r (Sum.inr x) z ∧ objectHolds U s (Sum.inr x) z)) :=
      fun x z => disjointUnion_pairwise_atMostOne
        (fun r hrb => disjointUnion_botObj_inr base m hne fs hrb x z) hloc
    clear hloc
    revert hbase hnt hpwR
    induction rs with
    | nil => intro _ _ _; exact List.Pairwise.nil
    | cons r tl ih =>
      intro hbase hnt hpwR
      refine List.pairwise_cons.mpr ⟨fun s hs z1 z2 ⟨hr, hs'⟩ => ?_,
        ih (List.pairwise_cons.mp hbase).2 (fun q hq => hnt q (List.mem_cons_of_mem _ hq))
           (fun x z => (List.pairwise_cons.mp (hpwR x z)).2)⟩
      cases z1 with
      | inl x =>
        obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inl base m hne fs (hnt r (List.mem_cons_self ..)) x z2).mp hr
        obtain ⟨y2, heq, hxy2⟩ := (disjointUnion_obj_inl base m hne fs (hnt s (List.mem_cons_of_mem _ hs)) x (Sum.inl y)).mp hs'
        cases Sum.inl.inj heq
        exact (List.pairwise_cons.mp hbase).1 s hs x y ⟨hxy, hxy2⟩
      | inr x =>
        exact (List.pairwise_cons.mp (hpwR x z2)).1 s hs ⟨hr, hs'⟩
  | inverseObjectProperties r s =>
    simp only [axiomNoTopProp, Bool.and_eq_true] at hnt
    simp only [isRightLocalAxiomFast, Bool.and_eq_true] at hloc
    intro z1 z2
    cases z1 with
    | inl x =>
      cases z2 with
      | inl y =>
        rw [disjointUnion_obj_inl base m hne fs hnt.1 x (Sum.inl y),
            disjointUnion_obj_inl base m hne fs hnt.2 y (Sum.inl x)]
        simp only [Sum.inl.injEq, exists_eq_left']
        exact hbase x y
      | inr y =>
        exact ⟨fun h => (by obtain ⟨_, heq, _⟩ := (disjointUnion_obj_inl base m hne fs hnt.1 x (Sum.inr y)).mp h; cases heq),
               fun h => absurd h (disjointUnion_botObj_inr base m hne fs hloc.2 y (Sum.inl x))⟩
    | inr x =>
      cases z2 with
      | inl y =>
        exact ⟨fun h => absurd h (disjointUnion_botObj_inr base m hne fs hloc.1 x (Sum.inl y)),
               fun h => (by obtain ⟨_, heq, _⟩ := (disjointUnion_obj_inl base m hne fs hnt.2 y (Sum.inr x)).mp h; cases heq)⟩
      | inr y =>
        exact ⟨fun h => absurd h (disjointUnion_botObj_inr base m hne fs hloc.1 x (Sum.inr y)),
               fun h => absurd h (disjointUnion_botObj_inr base m hne fs hloc.2 y (Sum.inr x))⟩
  | objectPropertyDomain r c =>
    simp only [axiomNoTopProp, Bool.and_eq_true] at hnt
    simp only [isRightLocalAxiomFast, Bool.or_eq_true] at hloc
    intro z1 z2 hr
    cases z1 with
    | inl x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt.1 x z2).mp hr
      exact (disjointUnion_classHolds_inl base m hne fs c hnt.2 x).mpr (hbase x y hxy)
    | inr x =>
      rcases hloc with hrb | hct
      · exact absurd hr (disjointUnion_botObj_inr base m hne fs hrb x z2)
      · exact (isZeroTopOnRight_sound base m hne fs c hnt.2).2 x hct
  | objectPropertyRange r c =>
    simp only [axiomNoTopProp, Bool.and_eq_true] at hnt
    simp only [isRightLocalAxiomFast, Bool.or_eq_true] at hloc
    intro z1 z2 hr
    cases z1 with
    | inl x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt.1 x z2).mp hr
      exact (disjointUnion_classHolds_inl base m hne fs c hnt.2 y).mpr (hbase x y hxy)
    | inr x =>
      rcases hloc with hrb | hct
      · exact absurd hr (disjointUnion_botObj_inr base m hne fs hrb x z2)
      · obtain ⟨y, rfl, _⟩ := (disjointUnion_obj_inr base m hne fs hnt.1 x z2).mp hr
        exact (isZeroTopOnRight_sound base m hne fs c hnt.2).2 y hct
  | functionalObjectProperty r =>
    simp only [axiomNoTopProp] at hnt
    simp only [isRightLocalAxiomFast] at hloc
    intro z1 z2 z3 h1 h2
    cases z1 with
    | inl x =>
      obtain ⟨y2, rfl, hxy2⟩ := (disjointUnion_obj_inl base m hne fs hnt x z2).mp h1
      obtain ⟨y3, rfl, hxy3⟩ := (disjointUnion_obj_inl base m hne fs hnt x z3).mp h2
      exact congrArg Sum.inl (hbase x y2 y3 hxy2 hxy3)
    | inr x => exact absurd h1 (disjointUnion_botObj_inr base m hne fs hloc x z2)
  | inverseFunctionalObjectProperty r =>
    simp only [axiomNoTopProp] at hnt
    simp only [isRightLocalAxiomFast] at hloc
    intro z1 z2 z3 h1 h2
    cases z2 with
    | inl x2 =>
      obtain ⟨y1, rfl, h1'⟩ := (disjointUnion_obj_inl base m hne fs hnt x2 z1).mp h1
      cases z3 with
      | inl x3 =>
        obtain ⟨y1', heq, h2'⟩ := (disjointUnion_obj_inl base m hne fs hnt x3 (Sum.inl y1)).mp h2
        cases Sum.inl.inj heq
        exact congrArg Sum.inl (hbase y1 x2 x3 h1' h2')
      | inr x3 => exact absurd h2 (disjointUnion_botObj_inr base m hne fs hloc x3 (Sum.inl y1))
    | inr x2 => exact absurd h1 (disjointUnion_botObj_inr base m hne fs hloc x2 z1)
  | reflexiveObjectProperty _ => cases hloc
  | irreflexiveObjectProperty r =>
    simp only [axiomNoTopProp] at hnt
    simp only [isRightLocalAxiomFast] at hloc
    intro z hz
    cases z with
    | inl x =>
      obtain ⟨y, heq, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt x (Sum.inl x)).mp hz
      cases Sum.inl.inj heq
      exact hbase x hxy
    | inr x => exact disjointUnion_botObj_inr base m hne fs hloc x (Sum.inr x) hz
  | symmetricObjectProperty r =>
    simp only [axiomNoTopProp] at hnt
    simp only [isRightLocalAxiomFast] at hloc
    intro z1 z2 hz
    cases z1 with
    | inl x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt x z2).mp hz
      exact (disjointUnion_obj_inl base m hne fs hnt y (Sum.inl x)).mpr ⟨x, rfl, hbase x y hxy⟩
    | inr x => exact absurd hz (disjointUnion_botObj_inr base m hne fs hloc x z2)
  | asymmetricObjectProperty r =>
    simp only [axiomNoTopProp] at hnt
    simp only [isRightLocalAxiomFast] at hloc
    intro z1 z2 h1 h2
    cases z1 with
    | inl x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt x z2).mp h1
      obtain ⟨x', heq, hyx⟩ := (disjointUnion_obj_inl base m hne fs hnt y (Sum.inl x)).mp h2
      cases Sum.inl.inj heq
      exact hbase x y hxy hyx
    | inr x => exact disjointUnion_botObj_inr base m hne fs hloc x z2 h1
  | transitiveObjectProperty r =>
    simp only [axiomNoTopProp] at hnt
    simp only [isRightLocalAxiomFast] at hloc
    intro z1 z2 z3 h1 h2
    cases z1 with
    | inl x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt x z2).mp h1
      obtain ⟨w, rfl, hyw⟩ := (disjointUnion_obj_inl base m hne fs hnt y z3).mp h2
      exact (disjointUnion_obj_inl base m hne fs hnt x (Sum.inl w)).mpr ⟨w, rfl, hbase x y w hxy hyw⟩
    | inr x => exact absurd h1 (disjointUnion_botObj_inr base m hne fs hloc x z2)
  | subDataProperty r s =>
    simp only [axiomNoTopProp, Bool.and_eq_true, bne_iff_ne] at hnt
    intro z d hd
    cases z with
    | inl x => exact hbase x d hd
    | inr _ => exact absurd hd hnt.1
  | equivalentDataProperties rs =>
    simp only [axiomNoTopProp, List.all_eq_true, bne_iff_ne] at hnt
    intro r hr s hs z d
    cases z with
    | inl x => exact hbase r hr s hs x d
    | inr _ => exact ⟨fun h => absurd h (hnt r hr), fun h => absurd h (hnt s hs)⟩
  | disjointDataProperties rs =>
    simp only [axiomNoTopProp, List.all_eq_true, bne_iff_ne] at hnt
    clear hloc
    revert hbase hnt
    induction rs with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons p tl ih =>
      intro hbase hnt
      refine List.pairwise_cons.mpr ⟨fun q hq z d ⟨hp, hq'⟩ => ?_,
        ih (List.pairwise_cons.mp hbase).2 (fun r hr => hnt r (List.mem_cons_of_mem _ hr))⟩
      cases z with
      | inl x => exact (List.pairwise_cons.mp hbase).1 q hq x d ⟨hp, hq'⟩
      | inr _ => exact hnt p (List.mem_cons_self ..) hp
  | dataPropertyDomain p c =>
    simp only [axiomNoTopProp, Bool.and_eq_true, bne_iff_ne] at hnt
    intro z d hd
    cases z with
    | inl x => exact (disjointUnion_classHolds_inl base m hne fs c hnt.2 x).mpr (hbase x d hd)
    | inr _ => exact absurd hd hnt.1
  | dataPropertyRange p dr =>
    simp only [axiomNoTopProp, bne_iff_ne] at hnt
    intro z d hd
    cases z with
    | inl x => exact (disjointUnion_dataHolds base m hne fs d dr).mpr (hbase x d hd)
    | inr _ => exact absurd hd hnt
  | functionalDataProperty p =>
    simp only [axiomNoTopProp, bne_iff_ne] at hnt
    intro z d1 d2 h1 h2
    cases z with
    | inl x => exact hbase x d1 d2 h1 h2
    | inr _ => exact absurd h1 hnt
  | datatypeDefinition d dr =>
    intro v
    exact (hbase v).trans (disjointUnion_dataHolds base m hne fs v dr).symm
  | hasKey c rs ds =>
    simp only [axiomNoTopProp, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hnt
    intro z1 z2 hc1 hc2 hn1 hn2 hrs hds
    cases z1 with
    | inr _ => exact hn1.elim
    | inl x1 =>
      cases z2 with
      | inr _ => exact hn2.elim
      | inl x2 =>
        apply congrArg Sum.inl
        refine hbase x1 x2
          ((disjointUnion_classHolds_inl base m hne fs c hnt.1.1 x1).mp hc1)
          ((disjointUnion_classHolds_inl base m hne fs c hnt.1.1 x2).mp hc2)
          hn1 hn2 (fun r hr => ?_) (fun p hp => hds p hp)
        obtain ⟨z, hnz, hz1, hz2⟩ := hrs r hr
        obtain ⟨w, rfl, h1'⟩ := (disjointUnion_obj_inl base m hne fs (hnt.1.2 r hr) x1 z).mp hz1
        obtain ⟨w2, heq, h2'⟩ := (disjointUnion_obj_inl base m hne fs (hnt.1.2 r hr) x2 (Sum.inl w)).mp hz2
        cases Sum.inl.inj heq
        exact ⟨w, hnz, h1', h2'⟩
  | sameIndividuals inds =>
    intro a ha b hb
    exact congrArg Sum.inl (hbase a ha b hb)
  | differentIndividuals inds =>
    clear hloc hnt
    revert hbase
    induction inds with
    | nil => intro _; exact List.Pairwise.nil
    | cons a tl ih =>
      intro hbase
      refine List.pairwise_cons.mpr ⟨fun b hb heq => (List.pairwise_cons.mp hbase).1 b hb (Sum.inl.inj heq),
        ih (List.pairwise_cons.mp hbase).2⟩
  | classAssertion c a =>
    exact (disjointUnion_classHolds_inl base m hne fs c hnt (base.individuals a)).mpr hbase
  | objectAssertion r a b =>
    exact (disjointUnion_obj_inl base m hne fs hnt (base.individuals a) (Sum.inl (base.individuals b))).mpr
      ⟨base.individuals b, rfl, hbase⟩
  | negativeObjectAssertion r a b =>
    intro hr
    obtain ⟨y, heq, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt (base.individuals a) (Sum.inl (base.individuals b))).mp hr
    exact hbase (Sum.inl.inj heq ▸ hxy)
  | dataAssertion p a l => exact hbase
  | negativeDataAssertion p a l => exact hbase

theorem disjointUnion_axiom_checked {dm : DatatypeMap} (base : Interpretation dm)
    (m : CBCanonicalModel) (hne : 0 < m.numNodes) (fs : ModuleExtraction.ModuleSig)
    {ax : Axiom} (hnt : axiomNoTopProp ax = true) (hi : axiomNoIndivData ax = true)
    (hbase : axiomHolds base ax)
    (hright : axiomHolds (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig) ax) :
    axiomHolds (disjointUnionInterp base m hne fs) ax := by
  let U := disjointUnionInterp base m hne fs
  let R := Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig
  cases ax with
  | subClassOf a b =>
    simp only [axiomNoTopProp, axiomNoIndivData, Bool.and_eq_true] at hnt hi
    intro z hz
    cases z with
    | inl x =>
      exact (disjointUnion_classHolds_inl base m hne fs b hnt.2 x).mpr
        (hbase x ((disjointUnion_classHolds_inl base m hne fs a hnt.1 x).mp hz))
    | inr y =>
      exact (disjointUnion_classHolds_inr base m hne fs b hnt.2 hi.2 y).mpr
        (hright y ((disjointUnion_classHolds_inr base m hne fs a hnt.1 hi.1 y).mp hz))
  | equivalentClasses cs =>
    simp only [axiomNoTopProp, axiomNoIndivData, List.all_eq_true] at hnt hi
    intro a ha b hb z
    cases z with
    | inl x =>
      exact (disjointUnion_classHolds_inl base m hne fs a (hnt a ha) x).trans
        ((hbase a ha b hb x).trans (disjointUnion_classHolds_inl base m hne fs b (hnt b hb) x).symm)
    | inr y =>
      exact (disjointUnion_classHolds_inr base m hne fs a (hnt a ha) (hi a ha) y).trans
        ((hright a ha b hb y).trans (disjointUnion_classHolds_inr base m hne fs b (hnt b hb) (hi b hb) y).symm)
  | disjointClasses cs =>
    simp only [axiomNoTopProp, axiomNoIndivData, List.all_eq_true] at hnt hi
    revert hbase hright hnt hi
    induction cs with
    | nil => intro _ _ _ _; exact List.Pairwise.nil
    | cons a tl ih =>
      intro hbase hright hnt hi
      refine List.pairwise_cons.mpr ⟨fun b hb z ⟨hza, hzb⟩ => ?_,
        ih (List.pairwise_cons.mp hbase).2 (List.pairwise_cons.mp hright).2
           (fun c hc => hnt c (List.mem_cons_of_mem _ hc)) (fun c hc => hi c (List.mem_cons_of_mem _ hc))⟩
      cases z with
      | inl x =>
        exact (List.pairwise_cons.mp hbase).1 b hb x
          ⟨(disjointUnion_classHolds_inl base m hne fs a (hnt a (List.mem_cons_self ..)) x).mp hza,
           (disjointUnion_classHolds_inl base m hne fs b (hnt b (List.mem_cons_of_mem _ hb)) x).mp hzb⟩
      | inr y =>
        exact (List.pairwise_cons.mp hright).1 b hb y
          ⟨(disjointUnion_classHolds_inr base m hne fs a (hnt a (List.mem_cons_self ..)) (hi a (List.mem_cons_self ..)) y).mp hza,
           (disjointUnion_classHolds_inr base m hne fs b (hnt b (List.mem_cons_of_mem _ hb)) (hi b (List.mem_cons_of_mem _ hb)) y).mp hzb⟩
  | disjointUnion h cs =>
    simp only [axiomNoTopProp, axiomNoIndivData, List.all_eq_true] at hnt hi
    refine ⟨fun z => ?_, ?_⟩
    · cases z with
      | inl x =>
        exact (hbase.1 x).trans (exists_congr fun c => and_congr_right fun hc =>
          (disjointUnion_classHolds_inl base m hne fs c (hnt c hc) x).symm)
      | inr y =>
        exact (hright.1 y).trans (exists_congr fun c => and_congr_right fun hc =>
          (disjointUnion_classHolds_inr base m hne fs c (hnt c hc) (hi c hc) y).symm)
    · have hpwB := hbase.2; have hpwR := hright.2
      clear hbase hright
      revert hnt hi hpwB hpwR
      induction cs with
      | nil => intro _ _ _ _; exact List.Pairwise.nil
      | cons a tl ih =>
        intro hnt hi hpwB hpwR
        refine List.pairwise_cons.mpr ⟨fun b hb z ⟨hza, hzb⟩ => ?_,
          ih (fun c hc => hnt c (List.mem_cons_of_mem _ hc)) (fun c hc => hi c (List.mem_cons_of_mem _ hc))
             (List.pairwise_cons.mp hpwB).2 (List.pairwise_cons.mp hpwR).2⟩
        cases z with
        | inl x =>
          exact (List.pairwise_cons.mp hpwB).1 b hb x
            ⟨(disjointUnion_classHolds_inl base m hne fs a (hnt a (List.mem_cons_self ..)) x).mp hza,
             (disjointUnion_classHolds_inl base m hne fs b (hnt b (List.mem_cons_of_mem _ hb)) x).mp hzb⟩
        | inr y =>
          exact (List.pairwise_cons.mp hpwR).1 b hb y
            ⟨(disjointUnion_classHolds_inr base m hne fs a (hnt a (List.mem_cons_self ..)) (hi a (List.mem_cons_self ..)) y).mp hza,
             (disjointUnion_classHolds_inr base m hne fs b (hnt b (List.mem_cons_of_mem _ hb)) (hi b (List.mem_cons_of_mem _ hb)) y).mp hzb⟩
  | subObjectProperty r s =>
    simp only [axiomNoTopProp, Bool.and_eq_true] at hnt
    intro z1 z2 hr
    cases z1 with
    | inl x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt.1 x z2).mp hr
      exact (disjointUnion_obj_inl base m hne fs hnt.2 x (Sum.inl y)).mpr ⟨y, rfl, hbase x y hxy⟩
    | inr x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inr base m hne fs hnt.1 x z2).mp hr
      exact (disjointUnion_obj_inr base m hne fs hnt.2 x (Sum.inr y)).mpr ⟨y, rfl, hright x y hxy⟩
  | subObjectPropertyChain rs s =>
    simp only [axiomNoTopProp, Bool.and_eq_true] at hnt
    intro z1 z2 hpath
    cases z1 with
    | inl x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_rolePath_inl base m hne fs rs hnt.1 x z2).mp hpath
      exact (disjointUnion_obj_inl base m hne fs hnt.2 x (Sum.inl y)).mpr ⟨y, rfl, hbase x y hxy⟩
    | inr x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_rolePath_inr base m hne fs rs hnt.1 x z2).mp hpath
      exact (disjointUnion_obj_inr base m hne fs hnt.2 x (Sum.inr y)).mpr ⟨y, rfl, hright x y hxy⟩
  | equivalentObjectProperties rs =>
    simp only [axiomNoTopProp, List.all_eq_true] at hnt
    intro r hr s hs z1 z2
    cases z1 with
    | inl x =>
      rw [disjointUnion_obj_inl base m hne fs (hnt r hr) x z2,
          disjointUnion_obj_inl base m hne fs (hnt s hs) x z2]
      exact exists_congr fun y => and_congr_right fun _ => hbase r hr s hs x y
    | inr x =>
      rw [disjointUnion_obj_inr base m hne fs (hnt r hr) x z2,
          disjointUnion_obj_inr base m hne fs (hnt s hs) x z2]
      exact exists_congr fun y => and_congr_right fun _ => hright r hr s hs x y
  | disjointObjectProperties rs =>
    simp only [axiomNoTopProp, List.all_eq_true] at hnt
    clear hi
    revert hbase hright hnt
    induction rs with
    | nil => intro _ _ _; exact List.Pairwise.nil
    | cons r tl ih =>
      intro hbase hright hnt
      refine List.pairwise_cons.mpr ⟨fun s hs z1 z2 ⟨hr, hs'⟩ => ?_,
        ih (List.pairwise_cons.mp hbase).2 (List.pairwise_cons.mp hright).2
           (fun q hq => hnt q (List.mem_cons_of_mem _ hq))⟩
      cases z1 with
      | inl x =>
        obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inl base m hne fs (hnt r (List.mem_cons_self ..)) x z2).mp hr
        obtain ⟨y2, heq, hxy2⟩ := (disjointUnion_obj_inl base m hne fs (hnt s (List.mem_cons_of_mem _ hs)) x (Sum.inl y)).mp hs'
        cases Sum.inl.inj heq
        exact (List.pairwise_cons.mp hbase).1 s hs x y ⟨hxy, hxy2⟩
      | inr x =>
        obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inr base m hne fs (hnt r (List.mem_cons_self ..)) x z2).mp hr
        obtain ⟨y2, heq, hxy2⟩ := (disjointUnion_obj_inr base m hne fs (hnt s (List.mem_cons_of_mem _ hs)) x (Sum.inr y)).mp hs'
        cases Sum.inr.inj heq
        exact (List.pairwise_cons.mp hright).1 s hs x y ⟨hxy, hxy2⟩
  | inverseObjectProperties r s =>
    simp only [axiomNoTopProp, Bool.and_eq_true] at hnt
    intro z1 z2
    cases z1 with
    | inl x =>
      cases z2 with
      | inl y =>
        rw [disjointUnion_obj_inl base m hne fs hnt.1 x (Sum.inl y),
            disjointUnion_obj_inl base m hne fs hnt.2 y (Sum.inl x)]
        simp only [Sum.inl.injEq, exists_eq_left']
        exact hbase x y
      | inr y =>
        exact ⟨fun h => (by obtain ⟨_, heq, _⟩ := (disjointUnion_obj_inl base m hne fs hnt.1 x (Sum.inr y)).mp h; cases heq),
               fun h => (by obtain ⟨_, heq, _⟩ := (disjointUnion_obj_inr base m hne fs hnt.2 y (Sum.inl x)).mp h; cases heq)⟩
    | inr x =>
      cases z2 with
      | inl y =>
        exact ⟨fun h => (by obtain ⟨_, heq, _⟩ := (disjointUnion_obj_inr base m hne fs hnt.1 x (Sum.inl y)).mp h; cases heq),
               fun h => (by obtain ⟨_, heq, _⟩ := (disjointUnion_obj_inl base m hne fs hnt.2 y (Sum.inr x)).mp h; cases heq)⟩
      | inr y =>
        rw [disjointUnion_obj_inr base m hne fs hnt.1 x (Sum.inr y),
            disjointUnion_obj_inr base m hne fs hnt.2 y (Sum.inr x)]
        exact ⟨fun ⟨_, he, h⟩ => ⟨x, rfl, (hright x y).mp (Sum.inr.inj he ▸ h)⟩,
               fun ⟨_, he, h⟩ => ⟨y, rfl, (hright x y).mpr (Sum.inr.inj he ▸ h)⟩⟩
  | objectPropertyDomain r c =>
    simp only [axiomNoTopProp, axiomNoIndivData, Bool.and_eq_true] at hnt hi
    intro z1 z2 hr
    cases z1 with
    | inl x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt.1 x z2).mp hr
      exact (disjointUnion_classHolds_inl base m hne fs c hnt.2 x).mpr (hbase x y hxy)
    | inr x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inr base m hne fs hnt.1 x z2).mp hr
      exact (disjointUnion_classHolds_inr base m hne fs c hnt.2 hi x).mpr (hright x y hxy)
  | objectPropertyRange r c =>
    simp only [axiomNoTopProp, axiomNoIndivData, Bool.and_eq_true] at hnt hi
    intro z1 z2 hr
    cases z1 with
    | inl x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt.1 x z2).mp hr
      exact (disjointUnion_classHolds_inl base m hne fs c hnt.2 y).mpr (hbase x y hxy)
    | inr x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inr base m hne fs hnt.1 x z2).mp hr
      exact (disjointUnion_classHolds_inr base m hne fs c hnt.2 hi y).mpr (hright x y hxy)
  | functionalObjectProperty r =>
    simp only [axiomNoTopProp] at hnt
    intro z1 z2 z3 h1 h2
    cases z1 with
    | inl x =>
      obtain ⟨y2, rfl, hxy2⟩ := (disjointUnion_obj_inl base m hne fs hnt x z2).mp h1
      obtain ⟨y3, rfl, hxy3⟩ := (disjointUnion_obj_inl base m hne fs hnt x z3).mp h2
      exact congrArg Sum.inl (hbase x y2 y3 hxy2 hxy3)
    | inr x =>
      obtain ⟨y2, rfl, hxy2⟩ := (disjointUnion_obj_inr base m hne fs hnt x z2).mp h1
      obtain ⟨y3, rfl, hxy3⟩ := (disjointUnion_obj_inr base m hne fs hnt x z3).mp h2
      exact congrArg Sum.inr (hright x y2 y3 hxy2 hxy3)
  | inverseFunctionalObjectProperty r =>
    simp only [axiomNoTopProp] at hnt
    intro z1 z2 z3 h1 h2
    cases z2 with
    | inl x2 =>
      obtain ⟨y1, rfl, h1'⟩ := (disjointUnion_obj_inl base m hne fs hnt x2 z1).mp h1
      cases z3 with
      | inl x3 =>
        obtain ⟨y1', heq, h2'⟩ := (disjointUnion_obj_inl base m hne fs hnt x3 (Sum.inl y1)).mp h2
        cases Sum.inl.inj heq
        exact congrArg Sum.inl (hbase y1 x2 x3 h1' h2')
      | inr x3 =>
        obtain ⟨_, heq, _⟩ := (disjointUnion_obj_inr base m hne fs hnt x3 (Sum.inl y1)).mp h2
        cases heq
    | inr x2 =>
      obtain ⟨y1, rfl, h1'⟩ := (disjointUnion_obj_inr base m hne fs hnt x2 z1).mp h1
      cases z3 with
      | inl x3 =>
        obtain ⟨_, heq, _⟩ := (disjointUnion_obj_inl base m hne fs hnt x3 (Sum.inr y1)).mp h2
        cases heq
      | inr x3 =>
        obtain ⟨y1', heq, h2'⟩ := (disjointUnion_obj_inr base m hne fs hnt x3 (Sum.inr y1)).mp h2
        cases Sum.inr.inj heq
        exact congrArg Sum.inr (hright y1 x2 x3 h1' h2')
  | reflexiveObjectProperty r =>
    simp only [axiomNoTopProp] at hnt
    intro z
    cases z with
    | inl x => exact (disjointUnion_obj_inl base m hne fs hnt x (Sum.inl x)).mpr ⟨x, rfl, hbase x⟩
    | inr x => exact (disjointUnion_obj_inr base m hne fs hnt x (Sum.inr x)).mpr ⟨x, rfl, hright x⟩
  | irreflexiveObjectProperty r =>
    simp only [axiomNoTopProp] at hnt
    intro z hz
    cases z with
    | inl x =>
      obtain ⟨y, heq, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt x (Sum.inl x)).mp hz
      cases Sum.inl.inj heq; exact hbase x hxy
    | inr x =>
      obtain ⟨y, heq, hxy⟩ := (disjointUnion_obj_inr base m hne fs hnt x (Sum.inr x)).mp hz
      cases Sum.inr.inj heq; exact hright x hxy
  | symmetricObjectProperty r =>
    simp only [axiomNoTopProp] at hnt
    intro z1 z2 hz
    cases z1 with
    | inl x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt x z2).mp hz
      exact (disjointUnion_obj_inl base m hne fs hnt y (Sum.inl x)).mpr ⟨x, rfl, hbase x y hxy⟩
    | inr x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inr base m hne fs hnt x z2).mp hz
      exact (disjointUnion_obj_inr base m hne fs hnt y (Sum.inr x)).mpr ⟨x, rfl, hright x y hxy⟩
  | asymmetricObjectProperty r =>
    simp only [axiomNoTopProp] at hnt
    intro z1 z2 h1 h2
    cases z1 with
    | inl x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt x z2).mp h1
      obtain ⟨x', heq, hyx⟩ := (disjointUnion_obj_inl base m hne fs hnt y (Sum.inl x)).mp h2
      cases Sum.inl.inj heq; exact hbase x y hxy hyx
    | inr x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inr base m hne fs hnt x z2).mp h1
      obtain ⟨x', heq, hyx⟩ := (disjointUnion_obj_inr base m hne fs hnt y (Sum.inr x)).mp h2
      cases Sum.inr.inj heq; exact hright x y hxy hyx
  | transitiveObjectProperty r =>
    simp only [axiomNoTopProp] at hnt
    intro z1 z2 z3 h1 h2
    cases z1 with
    | inl x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inl base m hne fs hnt x z2).mp h1
      obtain ⟨w, rfl, hyw⟩ := (disjointUnion_obj_inl base m hne fs hnt y z3).mp h2
      exact (disjointUnion_obj_inl base m hne fs hnt x (Sum.inl w)).mpr ⟨w, rfl, hbase x y w hxy hyw⟩
    | inr x =>
      obtain ⟨y, rfl, hxy⟩ := (disjointUnion_obj_inr base m hne fs hnt x z2).mp h1
      obtain ⟨w, rfl, hyw⟩ := (disjointUnion_obj_inr base m hne fs hnt y z3).mp h2
      exact (disjointUnion_obj_inr base m hne fs hnt x (Sum.inr w)).mpr ⟨w, rfl, hright x y w hxy hyw⟩
  | _ => cases hi


end Sabrina.OWL2.HornCB
