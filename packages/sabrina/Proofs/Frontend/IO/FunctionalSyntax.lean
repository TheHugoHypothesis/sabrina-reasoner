import Sabrina.Frontend.IO.FunctionalSyntax
import Proofs.Semantics.Rules.SWRL

/-! Proofs about `Sabrina.Frontend.IO.FunctionalSyntax`. -/

namespace Sabrina.OWL2.FunctionalSyntax

open Sabrina.OWL2

theorem decodeIRI_encodeIRI (s : IRI) : decodeIRI (encodeIRI s) = some s := rfl

theorem decodeIndividual_encodeIndividual (a : Individual) :
    decodeIndividual (encodeIndividual a) = some a := by
  cases a <;> rfl

theorem decodeObjectProperty_encodeObjectProperty (r : ObjectProperty) :
    decodeObjectProperty (encodeObjectProperty r) = some r := by
  cases r <;> rfl

theorem decodeLiteral_encodeLiteral (l : Literal) :
    decodeLiteral (encodeLiteral l) = some l := by
  cases l; rfl

theorem decodeFacet_encodeFacet (f : Facet) :
    decodeFacet (encodeFacet f) = some f := by
  cases f; rfl

private theorem mapM_decode_encode {α : Type} (enc : α → SExpr) (dec : SExpr → Option α)
    (h : ∀ x, dec (enc x) = some x) (xs : List α) :
    (xs.map enc).mapM dec = some xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.mapM_cons, h x, Bind.bind, Option.bind, ih, pure]

theorem decodeDataRange_encodeDataRange (d : DataRange) :
    decodeDataRange (encodeDataRange d) = some d := by
  induction d with
  | datatype _ => rfl
  | complement d ih => simp [encodeDataRange, decodeDataRange, ih]
  | intersection a b iha ihb => simp [encodeDataRange, decodeDataRange, iha, ihb, Bind.bind, Option.bind, pure]
  | union a b iha ihb => simp [encodeDataRange, decodeDataRange, iha, ihb, Bind.bind, Option.bind, pure]
  | oneOf ls =>
    simp [encodeDataRange, decodeDataRange, mapM_decode_encode encodeLiteral decodeLiteral decodeLiteral_encodeLiteral]
  | restriction dt fs =>
    simp [encodeDataRange, decodeDataRange, mapM_decode_encode encodeFacet decodeFacet decodeFacet_encodeFacet]

theorem decodeClassExpr_encodeClassExpr (c : ClassExpr) :
    decodeClassExpr (encodeClassExpr c) = some c := by
  induction c with
  | named _ => rfl
  | complement c ih => simp [encodeClassExpr, decodeClassExpr, ih]
  | intersection a b iha ihb => simp [encodeClassExpr, decodeClassExpr, iha, ihb, Bind.bind, Option.bind, pure]
  | union a b iha ihb => simp [encodeClassExpr, decodeClassExpr, iha, ihb, Bind.bind, Option.bind, pure]
  | oneOf inds =>
    simp [encodeClassExpr, decodeClassExpr, mapM_decode_encode encodeIndividual decodeIndividual decodeIndividual_encodeIndividual]
  | objectSome r c ih =>
    simp [encodeClassExpr, decodeClassExpr, decodeObjectProperty_encodeObjectProperty, ih, Bind.bind, Option.bind, pure]
  | objectAll r c ih =>
    simp [encodeClassExpr, decodeClassExpr, decodeObjectProperty_encodeObjectProperty, ih, Bind.bind, Option.bind, pure]
  | objectValue r a =>
    simp [encodeClassExpr, decodeClassExpr, decodeObjectProperty_encodeObjectProperty, decodeIndividual_encodeIndividual, Bind.bind, Option.bind, pure]
  | objectSelf r =>
    simp [encodeClassExpr, decodeClassExpr, decodeObjectProperty_encodeObjectProperty]
  | objectMin n r c ih =>
    simp [encodeClassExpr, decodeClassExpr, decodeObjectProperty_encodeObjectProperty, ih, Bind.bind, Option.bind, pure]
  | objectMax n r c ih =>
    simp [encodeClassExpr, decodeClassExpr, decodeObjectProperty_encodeObjectProperty, ih, Bind.bind, Option.bind, pure]
  | objectExact n r c ih =>
    simp [encodeClassExpr, decodeClassExpr, decodeObjectProperty_encodeObjectProperty, ih, Bind.bind, Option.bind, pure]
  | dataSome dp d => simp [encodeClassExpr, decodeClassExpr, decodeDataRange_encodeDataRange]
  | dataAll dp d => simp [encodeClassExpr, decodeClassExpr, decodeDataRange_encodeDataRange]
  | dataValue dp l => simp [encodeClassExpr, decodeClassExpr, decodeLiteral_encodeLiteral]
  | dataMin n dp d => simp [encodeClassExpr, decodeClassExpr, decodeDataRange_encodeDataRange]
  | dataMax n dp d => simp [encodeClassExpr, decodeClassExpr, decodeDataRange_encodeDataRange]
  | dataExact n dp d => simp [encodeClassExpr, decodeClassExpr, decodeDataRange_encodeDataRange]

theorem decodeAxiom_encodeAxiom (ax : Axiom) :
    decodeAxiom (encodeAxiom ax) = some ax := by
  cases ax <;> simp [encodeAxiom, decodeAxiom,
    decodeClassExpr_encodeClassExpr, decodeDataRange_encodeDataRange,
    decodeObjectProperty_encodeObjectProperty, decodeIndividual_encodeIndividual,
    decodeLiteral_encodeLiteral,
    mapM_decode_encode encodeClassExpr decodeClassExpr decodeClassExpr_encodeClassExpr,
    mapM_decode_encode encodeObjectProperty decodeObjectProperty decodeObjectProperty_encodeObjectProperty,
    mapM_decode_encode encodeIndividual decodeIndividual decodeIndividual_encodeIndividual,
    mapM_decode_encode encodeIRI decodeIRI decodeIRI_encodeIRI,
    Bind.bind, Option.bind, pure]

theorem decodeOntology_encodeOntology (o : Ontology) :
    decodeOntology (encodeOntology o) = some o := by
  simp [encodeOntology, decodeOntology, mapM_decode_encode encodeAxiom decodeAxiom decodeAxiom_encodeAxiom]

theorem encodeAxiom_injective (a1 a2 : Axiom) :
    encodeAxiom a1 = encodeAxiom a2 ↔ a1 = a2 :=
  ⟨fun h => Option.some.inj ((decodeAxiom_encodeAxiom a1).symm.trans (h ▸ decodeAxiom_encodeAxiom a2)),
   fun h => h ▸ rfl⟩

theorem encodeOntology_injective (o1 o2 : Ontology) :
    encodeOntology o1 = encodeOntology o2 ↔ o1 = o2 :=
  ⟨fun h => Option.some.inj ((decodeOntology_encodeOntology o1).symm.trans (h ▸ decodeOntology_encodeOntology o2)),
   fun h => h ▸ rfl⟩

end Sabrina.OWL2.FunctionalSyntax
