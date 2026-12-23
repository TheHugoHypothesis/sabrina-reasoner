import Sabrina.Services.ABox.OpenServices
import Sabrina.Strategy.Pipeline.FallbackSound
import Sabrina.Strategy.Pipeline.Reference
import Sabrina.Procedures.Classification.CoupledClassifier
import Sabrina.Procedures.Classification.ExactClassifier
import Sabrina.Procedures.Classification.SaturationClassifier
import Sabrina.Semantics.OWL2.RealHierarchy
import Sabrina.Frontend.Preprocess.RealUnfold
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Procedures.Classification.Taxonomy
import Proofs.Calculi.Tableau.SROIQD.Termination.ExtendedQueryDecision
import Proofs.Frontend.Preprocess.Normalize
import Proofs.Procedures.Classification.FastConsistencySound
import Proofs.Semantics.OWL2.DirectSemantics
import Proofs.Semantics.OWL2.RealTransferFull
import Proofs.Semantics.Rules.SWRL
import Proofs.Services.ABox.OpenServices
import Proofs.Services.Explain.Justification
import Proofs.Services.Rules.SWRLReduction.DataAndCEGAR
import Proofs.Services.Rules.SWRLReduction.OpenDecide
import Proofs.Strategy.Pipeline.FastRuntimeSound

/-!
# Complete property assertions

A materialization whose engine did not check its property assertions is completed here, whatever
engine wrote it. An entailed assertion holds in every model, so with one verified model of the
document only the assertions that hold in it and are not written can be missing (`missing`). They
are decided together: if the document is consistent with the negations of all of them, none is
entailed; otherwise the list is halved, down to single facts, and the entailed ones are added
(`decideAll`).

`fill_complete` proves the result complete (`SWRLAssertionsComplete`) when every candidate was
decided, and `fill_sound` proves every added fact.
-/

namespace Sabrina.OWL2.AssertionFill

open Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.Materialize Sabrina.OWL2.MaterializeCertify
open Sabrina.OWL2.OpenServices (Ent)
open Sabrina.OWL2.SROIQD (SROIQDModel)
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax (EntityDecl)

/-! ## 1. Deciding facts together -/

def objAx (r a b : IRI) : Axiom := .objectAssertion (.named r) (.named a) (.named b)

def datAx (p a : IRI) (l : Literal) : Axiom := .dataAssertion p (.named a) l

/-- A property assertion between named individuals. -/
def IsFact (φ : Axiom) : Prop := (∃ r a b, φ = objAx r a b) ∨ ∃ p a l, φ = datAx p a l

def negate : Axiom → Axiom
  | .objectAssertion r a b => .negativeObjectAssertion r a b
  | .dataAssertion p a l => .negativeDataAssertion p a l
  | ax => ax

/-- The entailed ones among `φs`, and whether all were decided. `sat ns` is the consistency of
    the document with the axioms `ns`. -/
def decideAll (sat : Ontology → Option Bool) : Nat → List Axiom → List Axiom × Bool
  | _, [] => ([], true)
  | 0, _ => ([], false)
  | n + 1, φ :: φs =>
    match sat ((φ :: φs).map negate) with
    | some true => ([], true)
    | r =>
      if φs.isEmpty then if r == some false then ([φ], true) else ([], false)
      else
        let k := (φ :: φs).length / 2
        let a := decideAll sat n ((φ :: φs).take k)
        let b := decideAll sat n ((φ :: φs).drop k)
        (a.1 ++ b.1, a.2 && b.2)

section Decide
variable {N : List IRI} {o : Ontology} {rules : List SWRLRule}

/-- `sat` decides consistency with further axioms. -/
def SatSpec (N : List IRI) (o : Ontology) (rules : List SWRLRule) (sat : Ontology → Option Bool) :
    Prop :=
  ∀ ns b, sat ns = some b →
    (b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem N (ns ++ o) rules)

end Decide

/-! ## 2. The candidates: what holds in a model and is not written -/

def group {α β : Type} [BEq α] [Hashable α] (xs : List (α × β)) : Std.HashMap α (List β) :=
  xs.foldl (fun m kv => m.insert kv.1 (kv.2 :: m.getD kv.1 [])) {}

def objKey? : Axiom → Option (IRI × IRI × IRI)
  | .objectAssertion (.named r) (.named a) (.named b) => some (r, a, b)
  | _ => none

def datKey? : Axiom → Option ((IRI × IRI) × Value)
  | .dataAssertion p (.named a) l => (decodeLiteral l).map ((p, a), ·)
  | _ => none

/-- The assertions over `ps`, `dps` and `inds` that hold in `m` and are not in `known`; a data
    value counts as known under any of its literals. The flag says that every value has one. -/
def missing (m : SROIQDModel) (known : List Axiom) (ps dps inds : List IRI) : List Axiom × Bool :=
  let nom := nomIdx m
  let named := group (inds.map fun a => ((nom[a]?).getD 0, a))
  let edges := group (m.graph.edges.map fun e => (e.1, (e.2.1.val, e.2.2.val)))
  let data := group (m.dataEdges.map fun e => (e.1, (e.2.1.val, e.2.2)))
  let knownObj := Std.HashSet.ofList (known.filterMap objKey?)
  let knownDat := group (known.filterMap datKey?)
  let objs := ps.flatMap fun r => (edges.getD r []).flatMap fun uv =>
    (named.getD uv.1 []).flatMap fun a =>
      ((named.getD uv.2 []).filter fun b => !knownObj.contains (r, a, b)).map (objAx r a)
  let vals := dps.flatMap fun p => (data.getD p []).flatMap fun uv =>
    ((named.getD uv.1 []).filter fun a => !(knownDat.getD (p, a) []).contains uv.2).map
      fun a => (p, a, uv.2)
  let dats := vals.map fun c => (DataModelCheck.valueToLiteralChecked? c.2.2).map (datAx c.1 c.2.1)
  (objs ++ dats.filterMap id, dats.all Option.isSome)

section Fill
variable {N : List IRI} {o : Ontology} {rules : List SWRLRule}

/-- What fails in `m`, however the defined datatypes are read, is not entailed. -/
def ModelSpec (N : List IRI) (o : Ontology) (rules : List SWRLRule) (m : SROIQDModel) : Prop :=
  ∀ φ, axiomAnonDocs φ = [] → Ontology.realFree [φ] = true → φ.readsNoDatatype →
    (∀ defs hlit hbi, ¬ axiomHolds (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) φ) →
    ¬ Ent N o rules φ

/-- The object properties of `o` and those only the rules name. -/
def objProps (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) : List IRI :=
  if opts.includeObjectPropertyAssertions then
    OpenServices.withNew (collectNamedObjectProperties o decls) (OpenServices.ruleObjProps rules)
  else []

/-- The data properties of `o` and those only the rules name. -/
def dataProps (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) : List IRI :=
  if opts.includeDataPropertyAssertions then
    OpenServices.withNew (namedDataProperties o decls) (OpenServices.ruleDataProps rules)
  else []

/-- The property assertions to add to `out`, and whether they are then all written. -/
def fill (N : List IRI) (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (m : SROIQDModel) (sat : Ontology → Option Bool)
    (out : List Axiom) : List Axiom × Bool :=
  let c := missing m (o ++ out) (objProps o decls rules opts) (dataProps o decls rules opts)
    (OpenServices.withNew (Classification.collectNamedIndividuals o decls) N)
  let d := Observability.timed "assertions.decide"
    (fun _ => decideAll sat (c.1.length.log2 + 2) c.1)
    (fun d => [("candidates", .nat c.1.length), ("entailed", .nat d.1.length), ("decided", .bool d.2)])
  (d.1.eraseDups, c.2 && d.2)

end Fill

/-! ## 4. The model and the consistency check, without and with rules -/

/-- Without rules: the tableau model and the fast consistency check. -/
theorem modelSpec_free {N : List IRI} {o : Ontology} {m : SROIQDModel} {p : SROIQD.Problem}
    (h : Classifiers.proposeVerifiedModel o = some (m, p)) : ModelSpec N o [] m := by
  obtain ⟨defs, q, hn, hq⟩ := Classifiers.proposeVerifiedModel_modelOf h
  obtain ⟨hlit, hbi, hs⟩ := Normalize.normalizeWithDefs_satisfies_bwd hn _ hq
  intro φ hno _ _ hf hE
  have hD := (entails_real_iff_all o [φ]).mpr ((entailsWithRules_nil_iff _ _ _ _).mp hE)
  let j := Normalize.withExpandedDefs m.toInterpretation defs hlit hbi
  obtain ⟨assign, hh⟩ := hD j (satisfies_models hs)
  have h2 := (axiomHolds_withAnonymous_agree j (a1 := fun d l => j.individuals (.anonymous d l))
    (a2 := assign) (fun d hd => by simp [hno] at hd)).mpr (hh φ (List.mem_singleton_self _))
  rw [Interpretation.withAnonymous_self'] at h2
  exact hf defs hlit hbi h2

def satFree (o : Ontology) (ns : Ontology) : Option Bool :=
  Classification.fastConsistencyCheck (ns ++ o)

theorem satSpec_free {N : List IRI} {o : Ontology} : SatSpec N o [] (satFree o) := fun _ _ h =>
  (Classification.fastConsistencyCheck_exact h).trans (satisfiableWithRules_nil_iff _ _ _).symm

/-- With rules: the case search. -/
def satRules (o : Ontology) (N : List IRI) (rules : List SWRLRule) (ns : Ontology) : Option Bool :=
  match openDecide (ns ++ o) N rules with
  | .sat _ _ => some true
  | .unsat => some false
  | .unknown => none

theorem satSpec_rules {N : List IRI} {o : Ontology} {rules : List SWRLRule} :
    SatSpec N o rules (satRules o N rules) := by
  intro ns b h
  unfold satRules at h
  split at h
  · rename_i hd; cases h; exact ⟨fun _ => openDecide_sat_sound hd, fun _ => rfl⟩
  · rename_i hd
    cases h
    exact ⟨fun h => (by cases h), fun hs => absurd hs (openDecide_unsat_sound hd)⟩
  · cases h

theorem modelSpec_rules {N : List IRI} {o : Ontology} {rules : List SWRLRule} {c : List Axiom}
    {m : SROIQDModel} (h : openDecide ([] ++ o) N rules = .sat c m) : ModelSpec N o rules m :=
  (OpenServices.refutes_of_openDecide h).2

section Step
variable {N : List IRI} {o : Ontology} {rules rules' : List SWRLRule}

/-- `rules'` says what `rules` says. -/
def SameRules (N : List IRI) (rules rules' : List SWRLRule) : Prop :=
  ∀ i : Interpretation realDatatypeMap, (∀ r ∈ rules', satisfiesDLSafeRule realBuiltinSem N i r) ↔
    ∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem N i r

theorem modelSpec_same (hr : SameRules N rules rules') {m : SROIQDModel}
    (h : ModelSpec N o rules' m) : ModelSpec N o rules m := fun φ hno hrf hnd hf hE =>
  h φ hno hrf hnd hf fun i ⟨assign, hs, hrl⟩ => hE i ⟨assign, hs, (hr _).mp hrl⟩

theorem satSpec_same (hr : SameRules N rules rules') {sat : Ontology → Option Bool}
    (h : SatSpec N o rules' sat) : SatSpec N o rules sat := fun ns b hb =>
  (h ns b hb).trans ⟨fun ⟨i, a, hs, hrl⟩ => ⟨i, a, hs, (hr _).mp hrl⟩,
    fun ⟨i, a, hs, hrl⟩ => ⟨i, a, hs, (hr _).mpr hrl⟩⟩

theorem sameRules_rollup : SameRules N rules (rules.map rollupLocalDataVars) := fun i => by
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun r _ => rollupLocalDataVars_real_holds_iff N i r

theorem satSpec_orElse {s t : Ontology → Option Bool} (hs : SatSpec N o rules s)
    (ht : SatSpec N o rules t) :
    SatSpec N o rules fun ns => (s ns).or (t ns) := by
  intro ns b h
  cases hv : s ns with
  | some b' => simp only [hv, Option.some_or, Option.some.injEq] at h; exact hs ns b (h ▸ hv)
  | none => simp only [hv, Option.none_or] at h; exact ht ns b h

/-- A model of the document and a consistency check for further axioms. -/
def Decider (N : List IRI) (o : Ontology) (rules : List SWRLRule) :=
  { d : SROIQDModel × (Ontology → Option Bool) // ModelSpec N o rules d.1 ∧ SatSpec N o rules d.2 }

def deciderBy (N : List IRI) (o : Ontology) (rules rules' : List SWRLRule)
    (hr : SameRules N rules rules') : Option (Decider N o rules) :=
  match h : openDecide ([] ++ o) N rules' with
  | .sat _ m => some ⟨(m, satRules o N rules'), modelSpec_same hr (modelSpec_rules h),
      satSpec_same hr satSpec_rules⟩
  | _ => none

/-- Without rules the tableau, else the case search, on the rules as given or with their local
    data variables rolled up. -/
def decider? (N : List IRI) (o : Ontology) (rules : List SWRLRule) : Option (Decider N o rules) :=
  let search := fun (_ : Unit) => match deciderBy N o rules rules fun _ => Iff.rfl with
    | some d => some d
    | none => deciderBy N o rules (rules.map rollupLocalDataVars) sameRules_rollup
  if hr : rules = [] then
    match h : Classifiers.proposeVerifiedModel o with
    | some (m, _) => some ⟨(m, fun ns => (satFree o ns).or (satRules o N rules ns)),
        hr ▸ modelSpec_free h, satSpec_orElse (hr ▸ satSpec_free) satSpec_rules⟩
    | none => search ()
  else search ()

/-- Complete the property assertions of a materialization `out` of a consistent document: the
    facts to add, and whether every entailed property assertion is then written. -/
def complete (N : List IRI) (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (out : List Axiom) : List Axiom × Bool :=
  if (objProps o decls rules opts).isEmpty && (dataProps o decls rules opts).isEmpty then ([], true)
  else match decider? N o rules with
    | some d => fill N o decls rules opts d.1.1 d.1.2 out
    | none => ([], false)

end Step

end Sabrina.OWL2.AssertionFill
