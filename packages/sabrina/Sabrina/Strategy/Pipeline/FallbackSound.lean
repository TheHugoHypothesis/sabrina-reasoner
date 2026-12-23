import Sabrina.Strategy.Pipeline.Runtime
import Sabrina.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer
import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Semantics.OWL2.RealTransfer
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Frontend.Preprocess.RealUnfold

/-! # The per-class tableau fallback is sound and complete

`classifyTableauFallback` decides consistency, unsatisfiable classes and named subsumptions with
`fastConsistencyCheck` on ⊥-modules, and saves calls with four kinds of extra information:

* told subsumers, closed transitively (`collectToldSups`): sound by construction;
* an initial model `initModel?` and a model of each class's module (`harvestInitModelInfo`): a
  world where `a` holds and `b` does not refutes `a ⊑ b`;
* classes outside the module's signature, which are not subsumers (`not_entails_sub_of_absent`);
* saturation seeds `sat?`, assumed valid (`SatSeedValid`).

`classifyTableauFallback_correct` states the result: on a real-free ontology, with a valid initial
model and valid seeds, the hierarchy is exact under the official semantics. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize

/-- `o ⊨ a ⊑ b` for named classes, under `datatypeMap`. -/
def Ent (o : Ontology) (a b : IRI) : Prop :=
  Entails datatypeMap o [.subClassOf (.named a) (.named b)]

/-! ## 2. Told subsumers -/

/-- `b` is a named conjunct of a class expression. -/
def NamedConj (b : IRI) : ClassExpr → Prop
  | .named c => c = b
  | .intersection x y => NamedConj b x ∨ NamedConj b y
  | _ => False

/-- Every told edge is between named classes of the set and is entailed. -/
def EdgesSound (o : Ontology) (nset : Std.HashSet IRI) (m : Std.HashMap IRI (Array IRI)) : Prop :=
  ∀ x y, y ∈ m.getD x #[] → x ∈ nset ∧ y ∈ nset ∧ Ent o x y

/-- Every told subsumer is a named class and is entailed. -/
def ToldSound (o : Ontology) (nset : Std.HashSet IRI) (T : Std.HashMap IRI (Std.HashSet IRI)) : Prop :=
  ∀ a s, T[a]? = some s → ∀ x ∈ s, x ∈ nset ∧ Ent o a x

/-- `cls` lists exactly the classes of `nset` that hold at world `w`. -/
def WorldCls (m : SROIQDModel) (nset : Std.HashSet IRI) (w : m.graph.World) (cls : Array IRI) : Prop :=
  (∀ c ∈ cls, m.graph.atom c w = true) ∧ (∀ c ∈ nset, m.graph.atom c w = true → c ∈ cls)

/-- One step of `harvestByWorld`. -/
def hbwStep (nset : Std.HashSet IRI) (m : SROIQDModel) (bw : Array (Array IRI))
    (cw : IRI × m.graph.World) : Array (Array IRI) :=
  if nset.contains cw.1 && cw.2.val < bw.size then bw.modify cw.2.val (·.push cw.1) else bw

/-- What `harvestInitModelInfo` promises: a listed class holds somewhere, and a named class missing
    from the possible subsumers of `a` is false at some world where `a` holds. -/
def HarvestOk (m : SROIQDModel) (nset : Std.HashSet IRI)
    (acc : Std.HashSet IRI × Std.HashMap IRI (Std.HashSet IRI)) : Prop :=
  (∀ a ∈ acc.1, ∃ w, m.graph.atom a w = true) ∧
  (∀ a ps, acc.2[a]? = some ps → ∀ b ∈ nset, b ∉ ps →
    ∃ w, m.graph.atom a w = true ∧ m.graph.atom b w = false)

/-! ## 4. A checked model refutes subsumptions -/

/-- `m` is a model of the normalized ontology. -/
def ModelOf (o : Ontology) (m : SROIQDModel) : Prop :=
  ∃ defs p, normalizeWithDefs o = some (defs, p) ∧ p.Models m.toInterpretation

/-- What a row of the fallback says about class `a`. -/
def RowOk (o : Ontology) (NC : List IRI) (a : IRI) (r : IRI × Bool × Std.HashSet IRI) : Prop :=
  r.1 = a ∧ (r.2.1 = true ↔ Ent o a nothing) ∧
    (r.2.1 = false → ∀ b, b ∈ r.2.2 ↔ b ∈ NC ∧ Ent o a b)

/-! ## 10. The fallback classifier -/

/-- What the fallback assumes of a saturation seed: clashed classes are unsatisfiable, known
    subsumers are entailed, and when certified, a non-critical class is satisfiable with every
    named subsumer known, and a nonempty non-critical set means the ontology is consistent. -/
def SatSeedValid (o : Ontology) (namedClasses : List IRI) (sat : SatSeedResult) : Prop :=
  (∀ a ∈ sat.clashed, Ent o a nothing) ∧
  (∀ a, ∀ b ∈ sat.knownSups.getD a #[], Ent o a b) ∧
  (sat.certified = true →
    (∀ a ∈ sat.nonCritical, a ≠ nothing → ¬ Ent o a nothing ∧
      ∀ b ∈ namedClasses, Ent o a b → b = a ∨ b = thing ∨ b ∈ sat.knownSups.getD a #[]) ∧
    (sat.nonCritical.isEmpty = false → Satisfiable datatypeMap o))

end Sabrina.OWL2.Classifiers
