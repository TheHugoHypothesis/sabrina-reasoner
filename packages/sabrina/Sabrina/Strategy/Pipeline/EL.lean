import Std.Data.HashSet
import Std.Data.HashMap
import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Calculi.Saturation.EL
import Sabrina.Calculi.Saturation.ParallelEL

/-! Single-pass EL classification and its direct OWL 2 normalization bridge. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.EL
open Sabrina.OWL2.Classification

protected def setOfPairs (ps : List (IRI × IRI)) : Std.HashSet (IRI × IRI) :=
  ps.foldl (fun s p => s.insert p) {}

/-! ### Single-pass polynomial EL++ classification -/

/-- Build an `Interpretation dm` (for ANY `dm : DatatypeMap`) from a checked `ELModel`. -/
def elModelToInterpretation (dm : DatatypeMap) (m : ELModel) (hne : m.nodes ≠ []) :
    Interpretation dm where
  Object := { u : IRI // u ∈ m.nodes }
  objectNonempty := match h : m.nodes with
    | [] => absurd h hne
    | x :: _ => ⟨⟨x, List.mem_cons_self ..⟩⟩
  Data := Option dm.Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := fun h => Option.some.inj h
  classes c x := m.hasCls c x.val = true
  objectProperties r x y := m.hasEdge r x.val y.val = true
  dataProperties p _ _ := p = topDataProperty
  individuals _ := match h : m.nodes with
    | [] => absurd h hne
    | x :: _ => ⟨x, List.mem_cons_self ..⟩
  datatypes r y :=
    if r = literalDatatype then True
    else match y with
      | some v => dm.valueSpace r v
      | none => False
  literalValue l := dm.lexicalValue l
  lexicalAgreement _ _ h := h
  named _ := True
  namedIndividual _ := trivial
  thingExt := fun x => by simp [ELModel.hasCls]
  nothingExt := fun x => by simp [ELModel.hasCls, thing, nothing]
  topObjectExt := fun x y => by simp [ELModel.hasEdge]
  bottomObjectExt := fun x y => by simp [ELModel.hasEdge, topObjectProperty, bottomObjectProperty]
  topDataExt := fun _ _ => rfl
  bottomDataExt := fun _ _ h => by simp [topDataProperty, bottomDataProperty] at h
  literalDatatypeExt := fun _ => by simp
  datatypeAgreement := fun r hr y => by
    have hne' : r ≠ literalDatatype := fun he => dm.literal_not_builtin (he ▸ hr)
    simp only [hne', ↓reduceIte]
    cases y with
    | none => simp
    | some v =>
      constructor
      · intro hv; exact ⟨v, hv, rfl⟩
      · rintro ⟨w, hw, heq⟩; cases heq; exact hw

def certifyELRow (axs : List ELAxiom) (sat : ELSaturation)
    (a : IRI) (m : ELModel) : List IRI → Option (List (IRI × IRI))
  | [] => some []
  | b :: rest =>
    match sat.subProofs.get? (a, b) with
    | some pf =>
      if checkELProof axs pf (.sub a b) then
        (certifyELRow axs sat a m rest).map fun tl => (a, b) :: tl
      else none
    | none =>
      if !m.hasCls b a then
        certifyELRow axs sat a m rest
      else none

def certifyELClasses (axs : List ELAxiom) (sat : ELSaturation)
    (allClasses : List IRI) : List IRI → Option (List IRI × List (IRI × IRI))
  | [] => some ([], [])
  | a :: rest =>
    match sat.subProofs.get? (a, nothing) with
    | some pfBot =>
      if checkELProof axs pfBot (.sub a nothing) then
        (certifyELClasses axs sat allClasses rest).map fun (us, ss) =>
          (a :: us, allClasses.map (fun b => (a, b)) ++ ss)
      else none
    | none =>
      let m := sat.extractReachableModel a
      if checkELModel axs m && m.nodes.contains a && m.hasCls a a && !m.hasCls nothing a then
        (certifyELRow axs sat a m allClasses).bind fun row =>
          (certifyELClasses axs sat allClasses rest).map fun (us, ss) =>
            (us, row ++ ss)
      else none

/-- Single-pass polynomial $\mathcal{EL}^{++}$ classifier: runs `saturateEL` ONCE
    for all `namedClasses`, verifies `O(n)` canonical models + `ELProof`s. -/
def classifyELSinglePass (axs : List ELAxiom) (namedClasses : List IRI) :
    Option ClassHierarchy :=
  let sat := saturateEL axs namedClasses
  match sat.subProofs.get? (thing, nothing) with
  | some pf =>
    if checkELProof axs pf (.sub thing nothing) then
      some {
        consistent := false
        classes := namedClasses
        unsatisfiable := namedClasses
        subsumptions := []
        equivalences := []
        directParents := []
      }
    else none
  | none =>
    let m0 := sat.extractReachableModel thing
    if checkELModel axs m0 then
      (certifyELClasses axs sat namedClasses namedClasses).map fun (unsat, subs) =>
        {
          consistent := true
          classes := namedClasses
          unsatisfiable := unsat
          subsumptions := subs
        }
    else none

/-! ### Direct EL++ normalization without auxiliary symbols -/

def directELAxiom : Axiom → Option (List ELAxiom)
  | .subClassOf (.named a) (.named b) => some [.sub1 a b]
  | .subClassOf (.intersection (.named a1) (.named a2)) (.named b) => some [.sub2 a1 a2 b]
  | .subClassOf (.named a) (.objectSome (.named r) (.named b)) => some [.existR a r b]
  | .subClassOf (.objectSome (.named r) (.named a)) (.named b) => some [.existL r a b]
  | .equivalentClasses [.named a, .named b] => some [.sub1 a b, .sub1 b a]
  | .disjointClasses [.named a, .named b] => some [.sub2 a b nothing]
  | .subObjectProperty (.named r) (.named s) => some [.roleSub r s]
  | .equivalentObjectProperties [.named r, .named s] => some [.roleSub r s, .roleSub s r]
  | .transitiveObjectProperty (.named r) => some [.roleChain r r r]
  | .subObjectPropertyChain [.named r1, .named r2] (.named s) => some [.roleChain r1 r2 s]
  | .objectPropertyDomain (.named r) (.named c) => some [.existL r thing c]
  | .reflexiveObjectProperty (.named r) => some [.roleRefl r]
  | _ => none

/-- Normalize a direct $\mathcal{EL}^{++}$ ontology with zero fresh auxiliary symbols. -/
def directELNormalize : Ontology → Option (List ELAxiom)
  | [] => some []
  | ax :: rest =>
    (directELAxiom ax).bind fun eas =>
      (directELNormalize rest).map fun tl => eas ++ tl

/-- Certified parallel polynomial $\mathcal{EL}^{++}$ classifier directly on OWL 2 `Ontology`.
    Dispatches to the parallel integer-interned single-model engine (`ParallelEL.classifyParallelELToHierarchy`)
    and falls back to `classifyELSinglePass` only if built-in top/bottom object properties appear. -/
def classifyDirectEL (o : Ontology) (namedClasses : List IRI) : Option ClassHierarchy :=
  (directELNormalize o).bind fun axs =>
    match ParallelEL.classifyParallelELToHierarchy axs namedClasses with
    | some h => some h
    | none => classifyELSinglePass axs namedClasses

end Sabrina.OWL2.Classifiers
