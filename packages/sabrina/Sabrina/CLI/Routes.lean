import Sabrina.CLI.Claim
import Sabrina.Calculi.Tableau.SROIQD.OntologyQueries
import Sabrina.Calculi.Tableau.SROIQD.Termination.OWLUniversal
import Sabrina.Calculi.Tableau.SROIQD.Termination.ObjectRoleBounds
import Sabrina.Frontend.Preprocess.Locality
import Sabrina.Procedures.Classification.FastConsistencySound
import Sabrina.Services.ABox.AssertionFill
import Sabrina.Services.ABox.MaterializeCertify
import Sabrina.Services.ABox.OpenServices
import Sabrina.Services.Explain.RuntimeSound
import Sabrina.Services.Rules.SWRLReduction.FastQuery
import Sabrina.Semantics.Rules.ConclusionEntailment
import Sabrina.Services.Rules.SWRLReduction.RuleClassifySound
import Sabrina.Strategy.Pipeline.FastRuntimeSound

/-!
# Decision routes with their proofs

Each route runs one engine and returns its answer with a `Proved` claim: the soundness theorem of
the engine, applied to the result just computed. The commands print answers from these values only,
so every `lean_verified: true` rests on the theorem named in the route.
-/

namespace Sabrina.CLI

open Sabrina.OWL2 Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax (ResolvedOFNClosure EntityDecl)
open Sabrina.OWL2.SWRL (realBuiltinSem)
open Sabrina.OWL2.SROIQD.Termination.ExactQuery (queryVerdictClaimWith)
open Sabrina.ALC (InclusionVerdict)

abbrev ConsAnswer (c : ResolvedOFNClosure) := (b : Bool) × Proved (Claim.consistency c b).Holds
abbrev QueryAnswer (c : ResolvedOFNClosure) (q : Axiom) :=
  (v : InclusionVerdict) × Proved (Claim.query c q v).Holds

/-- `x` with the equation that computed it, for use in a proof. -/
def withEq {α : Type} (x : Option α) : Option { a : α // x = some a } :=
  match x with
  | some a => some ⟨a, rfl⟩
  | none => none

/-! ## Documents without rules -/

section Free

variable {c : ResolvedOFNClosure}

theorem satC_free (h : c.rules = []) (E : List IRI) (A : Ontology) :
    SatC c E A ↔ Satisfiable realDatatypeMap (A ++ c.ontology) := by
  unfold SatC; rw [h]; exact SWRL.satisfiableWithRules_nil_iff _ _ _

theorem entC_free (h : c.rules = []) (E : List IRI) (q : Ontology) :
    EntC c E q ↔ Entails realDatatypeMap c.ontology q := by
  unfold EntC; rw [h]; exact SWRL.entailsWithRules_nil_iff _ _ _ _

theorem querySpec_free (h : c.rules = []) {q : Axiom} {v : InclusionVerdict}
    (hv : queryVerdictClaimWith realDatatypeMap c.ontology q v) : QuerySpec c q v := by
  have hs := satC_free h (SWRL.axiomNamedInds q) []
  have hq := satC_free h (SWRL.axiomNamedInds q) [q]
  have he := entC_free h (SWRL.axiomNamedInds q) [q]
  cases v with
  | entailed => exact ⟨hs.mpr hv.1, he.mpr hv.2⟩
  | refuted => exact ⟨hs.mpr hv.1, fun h => hv.2 (hq.mp h)⟩
  | independent => exact ⟨hq.mpr hv.2, fun h => hv.1 (he.mp h)⟩
  | inconsistent => exact fun h => hv (hs.mp h)

theorem claimWith_real {o : Ontology} {q : Axiom} {v : InclusionVerdict}
    (h : Normalize.queryVerdictClaim o q v) : queryVerdictClaimWith realDatatypeMap o q v := by
  have hs := satisfiable_real_iff_all o
  have hq := satisfiable_real_iff_all (q :: o)
  have he := entails_real_iff_all o [q]
  cases v with
  | entailed => exact ⟨hs.mp h.1, he.mp h.2⟩
  | refuted => exact ⟨hs.mp h.1, fun h' => h.2 (hq.mpr h')⟩
  | independent => exact ⟨fun h' => h.1 (he.mpr h'), hq.mp h.2⟩
  | inconsistent => exact fun h' => h (hs.mpr h')

/-- A verdict on a ⊥-module for the query holds of the whole ontology. -/
theorem claimWith_module {o M : Ontology} {σ : Profile.Sig} {q : Axiom} {v : InclusionVerdict}
    {d : DatatypeMap} (hm : ModuleExtraction.ValidBotModule o (Profile.axiomSig q) M σ)
    (h : queryVerdictClaimWith d M q v) : queryVerdictClaimWith d o q v := by
  have hs := hm.sat_iff (d := d)
  have he : Entails d o [q] ↔ Entails d M [q] := hm.entails_iff fun x hx => by
    rw [List.mem_singleton.mp hx]; exact Profile.Sig.Subset.refl _
  cases v with
  | entailed => exact ⟨hs.mpr h.1, he.mpr h.2⟩
  | refuted =>
    refine ⟨hs.mpr h.1, fun ⟨i, a, hi⟩ => h.2 ⟨i, a, fun ax hax => ?_⟩⟩
    rcases List.mem_cons.mp hax with rfl | hax
    · exact hi _ (.head _)
    · exact hi _ (.tail _ (hm.subset _ hax))
  | independent =>
    refine ⟨fun h' => h.1 (he.mp h'), ?_⟩
    obtain ⟨i, a, hi⟩ := h.2
    refine ⟨Profile.restrictToSig (i.withAnonymous a) σ, satisfies_models fun ax hax => ?_⟩
    rcases List.mem_cons.mp hax with rfl | hax
    · exact (Profile.restrictToSig_axiomHolds _ hm.seedSub).mpr (hi _ (.head _))
    · by_cases hin : ax ∈ M
      · exact (Profile.restrictToSig_axiomHolds _ (hm.modSig _ hin)).mpr (hi _ (.tail _ hin))
      · exact Profile.isBotLocalAxiom_sound _ σ (hm.localRest _ hax hin)
  | inconsistent => exact fun h' => h (hs.mp h')

theorem consistency_free (h : c.rules = []) {b : Bool}
    (hb : b = true ↔ Satisfiable realDatatypeMap c.ontology) :
    (Claim.consistency c b).Holds := hb.trans (satC_free h [] []).symm

theorem consistency_std (h : c.rules = []) {b : Bool}
    (hb : b = true ↔ Satisfiable datatypeMap c.ontology) :
    (Claim.consistency c b).Holds := consistency_free h (hb.trans (satisfiable_real_iff_all _))

theorem isEmpty_nil {α : Type} {l : List α} (h : l.isEmpty = true) : l = [] :=
  List.isEmpty_iff.mp h

/-- The classification pipeline on a rule-free ontology, restricted to `out`. -/
def classifyFree (o : Ontology) (decls : List EntityDecl) (w : Nat) (strategy : Strategy)
    (out : List IRI) : Option Classification.ClassHierarchy :=
  Classifiers.classifyOntologyFastRuntime o decls w none false strategy (some out)

theorem classifyFree_correct {o : Ontology} {decls : List EntityDecl} {w : Nat}
    {strategy : Strategy} {out : List IRI} {h : Classification.ClassHierarchy}
    (hc : classifyFree o decls w strategy out = some h) :
    Classification.HierarchyCorrect realDatatypeMap o out h :=
  Classifiers.classifyOntologyFastRuntime_correct (Classification.RealAgree.universal o) hc

theorem classifyFree_sat {o : Ontology} {decls : List EntityDecl} {w : Nat}
    {strategy : Strategy} {out : List IRI} {h : Classification.ClassHierarchy}
    (hc : classifyFree o decls w strategy out = some h) :
    h.consistent = true ↔ Satisfiable realDatatypeMap o := by
  have hcor := classifyFree_correct hc
  cases hb : h.consistent with
  | false => simpa using hcor.1 hb
  | true => simpa using (hcor.2 hb).1

/-- Consistency by the classification pipeline. -/
def consClassify (c : ResolvedOFNClosure) (hr : c.rules = []) (w : Nat) (strategy : Strategy) :
    Option (ConsAnswer c) :=
  (withEq (classifyFree c.ontology c.declarations w strategy [])).map fun ⟨h, hc⟩ =>
    ⟨h.consistent, .yes (consistency_free hr (classifyFree_sat hc))⟩

/-- Consistency by the reduction for `owl:real` and wider data. -/
def consReal (c : ResolvedOFNClosure) (hr : c.rules = []) : Option (ConsAnswer c) :=
  (withEq (SROIQD.Termination.WiderData.decideRealOntology? c.ontology)).map fun ⟨b, h⟩ =>
    ⟨b, .yes (consistency_free hr (SROIQD.Termination.WiderData.decideRealOntology_iff h))⟩

/-- Consistency by the grounding and role-bound decisions, which do not need simple roles. -/
def consObject (c : ResolvedOFNClosure) (hr : c.rules = []) : Option (String × ConsAnswer c) :=
  ((withEq (OWLUniversal.decideUniversalOntology? c.ontology)).map fun ⟨b, h⟩ =>
    ("universal-grounding", ⟨b, .yes (consistency_std hr
      (OWLUniversal.decideUniversalOntology_iff h))⟩)) <|>
  ((withEq (ObjectRoleBounds.decideObjectHierarchy? c.ontology)).map
    fun ⟨b, h⟩ => ("ranked-role-bounds", ⟨b, .yes (consistency_std hr
      (ObjectRoleBounds.decideObjectHierarchy_iff h))⟩))

/-- A checked tableau certificate for the normalized ontology decides consistency. -/
theorem consistency_evidence (hr : c.rules = []) {defs : Normalize.DatatypeDefs}
    {p : SROIQD.Problem} {e : SROIQD.Evidence}
    (hn : Normalize.normalizeWithDefs c.ontology = some (defs, p))
    (he : SROIQD.evidenceClaim p e) : (Claim.consistency c e.isModel).Holds := by
  refine consistency_std hr ?_
  rw [Normalize.normalizeWithDefs_sat_iff hn,
    SROIQD.satisfiable_iff_sat p (Normalize.normalizeWithDefs_root hn)]
  cases e <;> simpa [SROIQD.evidenceClaim, SROIQD.Evidence.isModel] using he

/-- Entailment by consistency, each check by the classification pipeline. -/
def entailsFree (o : Ontology) (decls : List EntityDecl) (q : Axiom) (w : Nat)
    (strategy : Strategy) : Except String (InclusionVerdict × String × Bool) :=
  match SROIQD.Termination.ExactQuery.negateQueryAxiom q with
  | none => .error "query axiom form is outside the supported exact query language"
  | some negAx =>
    let decls' := decls ++ SWRL.queryDecls q
    let decide := fun (extra : List Axiom) =>
      match classifyFree (extra ++ o) decls' w strategy [] with
      | some h => Except.ok (h.consistent, "hybrid-fast", true)
      | none => .error "ontology outside exact classification fragment"
    let general := fun (_ : Unit) => SWRL.verdictByConsistency decide q negAx
    match q with
    | .subClassOf (.named a) (.named b) =>
      match classifyFree o decls' w strategy [a, b].eraseDups with
      | some h =>
        if !h.consistent then .ok (.inconsistent, "hybrid-fast", true)
        else if h.subsumptions.contains (a, b) then .ok (.entailed, "hybrid-fast", true)
        else match decide [q] with
          | .error err => .error err
          | .ok (withQuery, e, _) => .ok (if withQuery then .independent else .refuted, e, true)
      | none => general ()
    | _ => general ()

theorem fastSpec_nil {N : List IRI} {o : Ontology} {q : Axiom} {v : InclusionVerdict}
    (h : SWRL.FastVerdictSpec N o [] q v) : queryVerdictClaimWith realDatatypeMap o q v := by
  have hs := SWRL.satisfiableWithRules_nil_iff realBuiltinSem N o
  have hq := SWRL.satisfiableWithRules_nil_iff realBuiltinSem N (q :: o)
  have he := SWRL.entailsWithRules_nil_iff realBuiltinSem N o [q]
  cases v with
  | entailed => exact ⟨hs.mp h.1, he.mp h.2⟩
  | refuted => exact ⟨hs.mp h.1, fun h' => h.2 (hq.mpr h')⟩
  | independent => exact ⟨fun h' => h.2 (he.mpr h'), hq.mp h.1⟩
  | inconsistent => exact fun h' => h (hs.mpr h')

theorem entailsFree_sound {o : Ontology} {decls : List EntityDecl} {q : Axiom} {w : Nat}
    {strategy : Strategy} {v : InclusionVerdict} {e : String}
    (h : entailsFree o decls q w strategy = .ok (v, e, true)) :
    queryVerdictClaimWith realDatatypeMap o q v := by
  unfold entailsFree at h
  split at h
  · cases h
  rename_i negAx hneg
  dsimp only at h
  have hd : ∀ extra ∈ [[], [negAx], [q]], ∀ b e,
      (match classifyFree (extra ++ o) (decls ++ SWRL.queryDecls q) w strategy [] with
        | some h => Except.ok (h.consistent, "hybrid-fast", true)
        | none => .error "ontology outside exact classification fragment" :
        Except String (Bool × String × Bool)) = .ok (b, e, true) →
      (b = true ↔ SWRL.SatisfiableWithRules realDatatypeMap realBuiltinSem [] (extra ++ o) []) := by
    intro extra _ b e he
    split at he
    · rename_i hier hc
      cases he
      exact (classifyFree_sat hc).trans (SWRL.satisfiableWithRules_nil_iff _ _ _).symm
    · cases he
  have hgen := fun h => fastSpec_nil (SWRL.verdictByConsistency_sound (v := v) (e := e) hneg hd h)
  split at h
  · rename_i a b
    split at h
    · rename_i hier hc
      have hcor := classifyFree_correct hc
      split at h
      · rename_i hb
        cases h
        exact hcor.1 (by simpa using hb)
      · rename_i hb
        obtain ⟨hsat, -, hsub⟩ := hcor.2 (by simpa using hb)
        have hmem : a ∈ [a, b].eraseDups ∧ b ∈ [a, b].eraseDups := by
          simp [List.mem_eraseDups]
        split at h
        · rename_i hin
          cases h
          exact ⟨hsat, ((hsub a b).mp (List.contains_iff_mem.mp hin)).2.2⟩
        · rename_i hin
          have hnot : ¬ Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] := fun h' =>
            hin (List.contains_iff_mem.mpr ((hsub a b).mpr ⟨hmem.1, hmem.2, h'⟩))
          split at h
          · cases h
          · rename_i wq e' v' hq
            simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at h
            obtain ⟨rfl, rfl⟩ := h
            have hv' : v' = true := by
              split at hq
              · cases hq; rfl
              · cases hq
            subst hv'
            have := (hd [.subClassOf (.named a) (.named b)] (by simp) wq e' hq).trans
              (SWRL.satisfiableWithRules_nil_iff _ _ _)
            cases wq with
            | false => exact ⟨hsat, fun h' => absurd (this.mpr h') (by simp)⟩
            | true => exact ⟨hnot, this.mp rfl⟩
    · exact hgen h
  · exact hgen h

/-- A query on a rule-free document, decided on a ⊥-module for it. -/
def queryModule (c : ResolvedOFNClosure) (hr : c.rules = []) (q : Axiom) (M : Ontology)
    {σ : Profile.Sig} (hm : ModuleExtraction.ValidBotModule c.ontology (Profile.axiomSig q) M σ)
    (w : Nat) (strategy : Strategy) : Except String (QueryAnswer c q × String) :=
  match h : entailsFree M c.declarations q w strategy with
  | .ok (v, e, true) => .ok (⟨v, .yes (querySpec_free hr
      (claimWith_module hm (entailsFree_sound h)))⟩, e)
  | .ok (v, e, false) => .ok (⟨v, .no⟩, e)
  | .error err => .error err

/-- The ⊥-module of `profileQueryFast` and `profileQueryWithIndex`. -/
theorem profileQueryFast_module (o : Ontology) (q : Axiom) :
    ModuleExtraction.ValidBotModule o (Profile.axiomSig q)
      (ModuleExtraction.profileQueryFast o (some q)).extractedModule
      (ModuleExtraction.extractBotModuleFast o (Profile.axiomSig q)).2 :=
  ModuleExtraction.extractBotModuleFast_valid o _

theorem profileQueryWithIndex_module (idx : ModuleExtraction.LocalityIndex) (o : Ontology)
    (q : Axiom) : ModuleExtraction.ValidBotModule o (Profile.axiomSig q)
      (ModuleExtraction.profileQueryWithIndex idx o (some q)).extractedModule
      (ModuleExtraction.extractBotModuleWithIndex idx o (Profile.axiomSig q)).2 :=
  ModuleExtraction.extractBotModuleWithIndex_valid idx o _

/-- A query by the extended query decision, with consistency by the fast checks. -/
def queryExtended (c : ResolvedOFNClosure) (hr : c.rules = []) (q : Axiom) :
    Option (QueryAnswer c q) :=
  (withEq (SROIQD.Termination.ExtendedQuery.classifyExtendedQueryWith
    Classification.fastConsistencyCheck c.ontology q)).map fun ⟨v, h⟩ =>
      ⟨v, .yes (querySpec_free hr (Classification.classifyExtendedQuery_fast_exact h))⟩

/-- A query by the reduction for `owl:real` and wider data. -/
def queryReal (c : ResolvedOFNClosure) (hr : c.rules = []) (q : Axiom) : Option (QueryAnswer c q) :=
  (withEq (SROIQD.Termination.ExtendedQuery.decideRealExtendedQuery? c.ontology q)).map
    fun ⟨v, h⟩ => ⟨v, .yes (querySpec_free hr
      (SROIQD.Termination.ExtendedQuery.decideRealExtendedQuery_sound h))⟩

/-- A named or complex subsumption by the grounding and role-bound decisions. -/
def queryObject (c : ResolvedOFNClosure) (hr : c.rules = []) :
    (q : Axiom) → Option (String × QueryAnswer c q)
  | .subClassOf a b =>
    ((withEq (OWLUniversal.decideUniversalSubclass? c.ontology a b)).map
      fun ⟨v, h⟩ => ("universal-grounding", ⟨v, .yes (querySpec_free hr (claimWith_real
        (OWLUniversal.decideUniversalSubclass_sound h)))⟩)) <|>
    ((withEq (OWLUniversal.decideObjectSubclass? c.ontology a b)).map
      fun ⟨v, h⟩ => ("ranked-role-bounds", ⟨v, .yes (querySpec_free hr (claimWith_real
        (OWLUniversal.decideObjectSubclass_sound h)))⟩))
  | _ => none

/-- Checked inclusion certificates on the normalized ⊥-module. -/
theorem query_inclusion (hr : c.rules = []) {q : Axiom} {M : Ontology} {σ : Profile.Sig}
    (hm : ModuleExtraction.ValidBotModule c.ontology (Profile.axiomSig q) M σ)
    {defs : Normalize.DatatypeDefs} {p : SROIQD.Problem} {inc : SROIQD.Inclusion} {n : Nat}
    {e : SROIQD.InclusionEvidence} (hn : Normalize.normalizeWithDefs M = some (defs, p))
    (hq : Normalize.queryToInclusions defs q = some [inc])
    (hc : SROIQD.checkInclusion p inc n e = true) : (Claim.query c q e.verdict).Holds :=
  querySpec_free hr (claimWith_module hm (claimWith_real
    (Normalize.checkOntologyQuery_sound hn hq hc)))

/-- Checked certificates for the two halves of an equivalence. The two `independent` halves can
    still be inconsistent together, so that verdict is not proved here. -/
theorem query_equivalence (hr : c.rules = []) {q : Axiom} {M : Ontology} {σ : Profile.Sig}
    (hm : ModuleExtraction.ValidBotModule c.ontology (Profile.axiomSig q) M σ)
    {defs : Normalize.DatatypeDefs} {p : SROIQD.Problem} {i1 i2 : SROIQD.Inclusion} {n : Nat}
    {e1 e2 : SROIQD.InclusionEvidence} (hn : Normalize.normalizeWithDefs M = some (defs, p))
    (hq : Normalize.queryToInclusions defs q = some [i1, i2])
    (h1 : SROIQD.checkInclusion p i1 n e1 = true) (h2 : SROIQD.checkInclusion p i2 n e2 = true)
    (hv : Normalize.equivVerdict e1 e2 ≠ .independent) :
    (Claim.query c q (Normalize.equivVerdict e1 e2)).Holds := by
  have h := Normalize.checkOntologyEquivQuery_sound hn hq h1 h2
  refine querySpec_free hr (claimWith_module hm (claimWith_real ?_))
  revert h hv
  cases Normalize.equivVerdict e1 e2 <;> intro hv h
  · exact h
  · exact h
  · exact absurd rfl hv
  · exact h

theorem inconsistent_holds (h : ¬ SatC c) : (Claim.consistency c false).Holds := by
  simpa [Claim.Holds] using h

theorem not_satC (h : (Claim.consistency c false).Holds) : ¬ SatC c := fun hs => by
  have := h.mpr hs; cases this

/-- Consistency by the EL decision, with its certificate. -/
def consEL (c : ResolvedOFNClosure) (hr : c.rules = []) {axs : List EL.ELAxiom}
    (hn : EL.normalizeEL c.ontology = some axs) :
    Option (ConsAnswer c × Sum EL.ELModel EL.ELProof) :=
  match h : EL.decideELConsistency axs with
  | some (.inl m) => some (⟨true, .yes (consistency_free hr ⟨fun _ => (EL.normalizeEL_sat_iff hn).mp
      ((EL.decideELConsistency_sound_with _).1 m h), fun _ => rfl⟩)⟩, .inl m)
  | some (.inr pf) => some (⟨false, .yes (inconsistent_holds fun hs =>
      (EL.decideELConsistency_sound_with _).2 pf h
        ((EL.normalizeEL_sat_iff hn).mpr ((satC_free hr [] []).mp hs)))⟩, .inr pf)
  | none => none

/-- The outcome of the bounded search for inclusion certificates. -/
inductive Searched (c : ResolvedOFNClosure) (q : Axiom) where
  | found (a : QueryAnswer c q) (evidence : List SROIQD.InclusionEvidence)
  | undecided
  /-- Proposed evidence failed the checker. -/
  | rejected
  /-- The query does not reduce to one or two inclusions. -/
  | outside

/-- Search certificates for the inclusions `incs` of `q` over a ⊥-module, within `limits`. -/
def searchQuery (hr : c.rules = []) {q : Axiom} {M : Ontology} {σ : Profile.Sig}
    (hm : ModuleExtraction.ValidBotModule c.ontology (Profile.axiomSig q) M σ)
    {defs : Normalize.DatatypeDefs} {p : SROIQD.Problem}
    (hn : Normalize.normalizeWithDefs M = some (defs, p)) (incs : List SROIQD.Inclusion)
    (hq : Normalize.queryToInclusions defs q = some incs) (limits : SROIQD.Limits) :
    Searched c q :=
  let pair := fun (i : SROIQD.Inclusion) => do
    let a ← SROIQD.propose (SROIQD.counterProblem p i) limits
    let b ← SROIQD.propose (SROIQD.inclusionProblem p i) limits
    return (⟨a, b⟩ : SROIQD.InclusionEvidence)
  match incs, hq with
  | [i], hq => match pair i with
    | none => .undecided
    | some e => if hc : SROIQD.checkInclusion p i limits.worlds e = true then
        .found ⟨e.verdict, .yes (query_inclusion hr hm hn hq hc)⟩ [e]
      else .rejected
  | [i1, i2], hq => match pair i1, pair i2 with
    | some e1, some e2 =>
      if h1 : SROIQD.checkInclusion p i1 limits.worlds e1 = true then
        if h2 : SROIQD.checkInclusion p i2 limits.worlds e2 = true then
          .found ⟨Normalize.equivVerdict e1 e2,
            if hv : Normalize.equivVerdict e1 e2 ≠ .independent then
              .yes (query_equivalence hr hm hn hq h1 h2 hv) else .no⟩ [e1, e2]
        else .rejected
      else .rejected
    | _, _ => .undecided
  | _, _ => .outside

/-- A consistency answer of an inconsistent document decides every query. -/
theorem query_inconsistent {q : Axiom} (h : ¬ SatC c) : (Claim.query c q .inconsistent).Holds :=
  fun hs => h (Materialize.satisfiableWithRules_names_mono (fun x hx => by
    simp only [ruleInds, SWRL.collectNamedIndividuals, List.mem_eraseDups, List.mem_append,
      List.append_nil] at hx ⊢
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)) hs)

/-! ### Classification -/

abbrev ClassesAnswer (c : ResolvedOFNClosure) :=
  (a : Classification.ClassAnswer) × Proved (Claim.classification c a).Holds

theorem classification_free (hr : c.rules = []) {a : Classification.ClassAnswer}
    (h : Classification.AnswerCorrect (Satisfiable realDatatypeMap c.ontology)
      (Classifiers.collectOutputClasses c.ontology c.declarations none)
      (fun x => Entails realDatatypeMap c.ontology [.subClassOf (.named x) (.named nothing)])
      (fun x y => Entails realDatatypeMap c.ontology [.subClassOf (.named x) (.named y)]) a) :
    (Claim.classification c a).Holds := by
  have hs := propext (satC_free hr [] [])
  have hNC : classifiedClasses c = Classifiers.collectOutputClasses c.ontology c.declarations none := by
    simp [classifiedClasses, hr]
  simp only [Claim.Holds, hs, hNC, propext (entC_free hr _ _), List.nil_append]
  exact h

/-- The answer printed for a hierarchy: classes, equivalence groups, direct parents, counts. -/
def classAnswer (c : ResolvedOFNClosure) (h : Classification.ClassHierarchy) (w : Nat) :
    Classification.ClassAnswer :=
  Observability.timed "taxonomy" (fun _ => h.answer (fun _ => classifiedClasses c) w)

theorem classAnswer_eq (c : ResolvedOFNClosure) (h : Classification.ClassHierarchy) (w : Nat) :
    classAnswer c h w = h.answer (fun _ => classifiedClasses c) w := Observability.timed_eq ..

def classesFast (c : ResolvedOFNClosure) (hr : c.rules = []) (w : Nat) (profilePairs : Bool)
    (strategy : Strategy) : Option (ClassesAnswer c) :=
  (withEq (Classifiers.classifyOntologyFastRuntime c.ontology c.declarations w none profilePairs
    strategy)).map fun ⟨h, hc⟩ => ⟨classAnswer c h w, .yes (classification_free hr (by
      rw [classAnswer_eq, show classifiedClasses c = _ from if_pos (by simp [hr])]
      exact Classifiers.classifyOntologyFastRuntime_answer hc))⟩

def classesAbstraction (c : ResolvedOFNClosure) (hr : c.rules = []) (w : Nat)
    (strategy : Strategy) (minInds maxRounds : Nat) : Option (ClassesAnswer c) :=
  (withEq (ABoxAbstraction.classifyWithAbstractionRuntime c.ontology c.declarations w none strategy
    minInds maxRounds)).map fun ⟨h, hc⟩ => ⟨classAnswer c h w, .yes (classification_free hr (by
      rw [classAnswer_eq, show classifiedClasses c = _ from if_pos (by simp [hr])]
      exact ABoxAbstraction.classifyWithAbstractionRuntime_answer hc))⟩

abbrev CompactResult (c : ResolvedOFNClosure) :=
  (h : ParallelEL.CompactELHierarchy) × Proved (Claim.compact c h).Holds

def compactEL (c : ResolvedOFNClosure) (hr : c.rules = []) (w : Nat) : Option (CompactResult c) :=
  (withEq (Classifiers.classifyOntologyCompactELRuntime c.ontology c.declarations w)).map
    fun ⟨h, hc⟩ => ⟨h, .yes ⟨hr, Classifiers.classifyOntologyCompactELRuntime_correct hc⟩⟩

def compactModular (c : ResolvedOFNClosure) (hr : c.rules = []) (w : Nat) (profilePairs : Bool)
    (strategy : Strategy) : Option (CompactResult c) :=
  (withEq (Classifiers.classifyOntologyModularRuntime c.ontology c.declarations w profilePairs
    strategy)).map
    fun ⟨h, hc⟩ => ⟨h, .yes ⟨hr, Classifiers.classifyOntologyModularRuntime_correct hc⟩⟩

/-! ### Materialization -/

/-- The outcome of a materialization: no model, or facts with what is known about them. -/
inductive MatAnswer (c : ResolvedOFNClosure) (opts : Materialize.MaterializeOptions) where
  | inconsistent (p : Proved (Claim.consistency c false).Holds)
  | facts (axs : List Axiom) (core assertions : Bool)
      (p : Proved (Claim.materialization c opts axs core assertions).Holds)

def matOf {opts : Materialize.MaterializeOptions} (res : Materialize.MaterializeResult)
    (core assertions verified : Bool)
    (h0 : verified = true → res.consistent = false → ¬ SatC c)
    (h1 : verified = true → res.consistent = true →
      (Claim.materialization c opts res.inferredAxioms core assertions).Holds) : MatAnswer c opts :=
  if hc : res.consistent = true then
    .facts res.inferredAxioms core assertions (.when verified fun hv => h1 hv hc)
  else .inconsistent (.when verified fun hv => inconsistent_holds (h0 hv (by simpa using hc)))

theorem allDecls_free (hr : c.rules = []) : allDecls c = c.declarations := by
  simp [allDecls, Materialize.ruleDecls, hr, Classification.dedupIRIs]

def matFree (c : ResolvedOFNClosure) (hr : c.rules = []) (opts : Materialize.MaterializeOptions)
    (w : Nat) (strategy : Strategy) : Option (MatAnswer c opts) :=
  (withEq (Materialize.materializeRuleFreePipeline c.ontology c.declarations opts w strategy)).map
    fun ⟨res, h⟩ => matOf res true res.assertionsComplete true
      (fun _ hb hs => (Materialize.materializeRuleFreePipeline_sound_complete h).1 hb
        ((satC_free hr [] []).mp hs))
      (fun _ hb => by
        obtain ⟨hsat, hsnd, hcore, hall⟩ :=
          (Materialize.materializeRuleFreePipeline_sound_complete h).2 hb
        have he := fun q => entC_free hr [] q
        refine ⟨(satC_free hr [] []).mpr hsat, fun ax hax => (he _).mpr (hsnd ax hax),
          fun _ => ?_, fun ha => ?_⟩ <;> rw [allDecls_free hr]
        · exact
            { subClasses := fun h1 a b ha hb hq => hcore.subClasses h1 a b ha hb ((he _).mp hq)
              classAssertions := fun h1 a b ha hb hq =>
                hcore.classAssertions h1 a b ha hb ((he _).mp hq)
              sameIndividuals := fun h1 a b ha hb hn hq =>
                hcore.sameIndividuals h1 a b ha hb hn ((he _).mp hq)
              subObjectProperties := fun h1 a b ha hb hn hq =>
                hcore.subObjectProperties h1 a b ha hb hn ((he _).mp hq)
              subDataProperties := fun h1 a b ha hb hn hq =>
                hcore.subDataProperties h1 a b ha hb hn ((he _).mp hq) }
        · exact
            { objectPropertyAssertions := fun h1 r a b hr' ha' hb' hq =>
                (hall ha).objectPropertyAssertions h1 r a b hr' ha' hb' ((he _).mp hq)
              dataPropertyAssertions := fun h1 dp a v x hd ha' hv hq =>
                (hall ha).dataPropertyAssertions h1 dp a v x hd ha' hv ((he _).mp hq) })

/-! ### Justifications -/

/-- Justifications over axioms as justifications over axioms and rules. -/
def asSources (r : Justification.Explained Axiom) : Justification.Explained Justification.Source :=
  { holds := r.holds, minimal := r.minimal.map (·.map .ax), complete := r.complete }

theorem minimalSet_ax {o J : Ontology} {P : List Justification.Source → Prop}
    {P' : Ontology → Prop} (hP : ∀ J : Ontology, P (J.map .ax) ↔ P' J) :
    Justification.MinimalSet P (Justification.sourcesOf o []) (J.map .ax) ↔
      Justification.MinimalSet P' o J := by
  have hf : ∀ a : Axiom, (J.map Justification.Source.ax).filter (fun x => x != .ax a) =
      (J.filter (· != a)).map .ax := by
    intro a
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun x _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Function.comp, bne_iff_ne, ne_eq, Justification.Source.ax.injEq]
  unfold Justification.MinimalSet
  refine and_congr ?_ (and_congr (hP J) ?_)
  · simp [Justification.sourcesOf]
  · constructor
    · intro h a ha hp
      exact h (.ax a) (List.mem_map_of_mem ha) (by rw [hf]; exact (hP _).mpr hp)
    · intro h s hs hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      rw [hf] at hp
      exact h a ha ((hP _).mp hp)

theorem justSpec_free (hr : c.rules = []) {P : List Justification.Source → Prop}
    {P' : Ontology → Prop} (hP : ∀ J : Ontology, P (J.map .ax) ↔ P' J)
    {r : Justification.Explained Axiom}
    (h1 : ∀ J ∈ r.minimal, Justification.MinimalSet P' c.ontology J)
    (h2 : r.minimal.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G))
    (h3 : r.complete = true → ∀ J, Justification.MinimalSet P' c.ontology J →
      ∃ F ∈ r.minimal, ∀ a, a ∈ F ↔ a ∈ J) : JustSpec c P (asSources r) := by
  unfold JustSpec
  rw [hr]
  refine ⟨fun J hJ => ?_, ?_, fun hc J hJ => ?_⟩
  · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hJ
    exact (minimalSet_ax hP).mpr (h1 F hF)
  · refine List.pairwise_map.mpr (h2.imp fun hne h => hne fun a => ?_)
    simpa using h (.ax a)
  · have hJ' : J = (Justification.axiomsOf J).map .ax := by
      have : ∀ s ∈ J, ∃ a, s = .ax a := fun s hs => by
        have := hJ.1 s hs
        simp only [Justification.sourcesOf, List.map_nil, List.append_nil, List.mem_map] at this
        obtain ⟨a, _, rfl⟩ := this
        exact ⟨a, rfl⟩
      clear hJ
      induction J with
      | nil => rfl
      | cons s J ih =>
        obtain ⟨a, rfl⟩ := this s (.head _)
        have := ih fun s hs => this s (.tail _ hs)
        simp only [Justification.axiomsOf, List.filterMap_cons, List.map_cons, List.cons.injEq,
          true_and] at this ⊢
        exact this
    rw [hJ'] at hJ
    obtain ⟨F, hF, hFJ⟩ := h3 hc _ ((minimalSet_ax hP).mp hJ)
    refine ⟨F.map .ax, List.mem_map_of_mem hF, fun s => ?_⟩
    rw [hJ']
    simp only [List.mem_map, hFJ]

theorem axiomsOf_map (J : Ontology) : Justification.axiomsOf (J.map .ax) = J := by
  simpa [Justification.sourcesOf] using Justification.axiomsOf_sourcesOf J []

theorem rulesOf_map (J : Ontology) : Justification.rulesOf (J.map .ax) = [] := by
  simpa [Justification.sourcesOf] using Justification.rulesOf_sourcesOf J []

abbrev InconsistencyExplained (c : ResolvedOFNClosure) :=
  (r : Justification.Explained Justification.Source) × Proved (Claim.explainInconsistency c r).Holds
abbrev EntailmentExplained (c : ResolvedOFNClosure) (q : Axiom) :=
  (r : Justification.Explained Justification.Source) × Proved (Claim.explainEntailment c q r).Holds

def explainInconsistencyFree (c : ResolvedOFNClosure) (hr : c.rules = []) (limit : Option Nat)
    (w : Nat) : Option (InconsistencyExplained c) :=
  (withEq (Justification.explainInconsistencyRuntime c.ontology limit w)).map fun ⟨r, h⟩ =>
    ⟨asSources r, .yes (by
      obtain ⟨h0, h1, h2, h3, -⟩ := Justification.explainInconsistencyRuntime_correct h
      refine ⟨h0.trans (not_congr (satC_free hr [] []).symm), ?_⟩
      refine justSpec_free hr (P' := fun x => ¬ Satisfiable realDatatypeMap x) (fun J => ?_)
        (fun J hJ => Justification.minimalSet_unsat.mpr (h1 J hJ)) h2
        (fun hc J hJ => h3 hc J (Justification.minimalSet_unsat.mp hJ))
      unfold Justification.InconsistentR
      rw [axiomsOf_map, rulesOf_map]
      exact not_congr (SWRL.satisfiableWithRules_nil_iff _ _ _))⟩

def explainEntailmentFree (c : ResolvedOFNClosure) (hr : c.rules = []) (q : Axiom)
    (limit : Option Nat) (w : Nat) : Option (EntailmentExplained c q) :=
  (withEq (Justification.explainEntailmentRuntime c.ontology q limit w)).map fun ⟨r, h⟩ =>
    ⟨asSources r, .yes (by
      obtain ⟨h0, h1, h2, h3, -⟩ := Justification.explainEntailmentRuntime_correct h
      refine ⟨h0.trans (entC_free hr _ _).symm, ?_⟩
      refine justSpec_free hr (P' := fun x => Entails realDatatypeMap x [q]) (fun J => ?_)
        h1 h2 h3
      unfold Justification.EntailsR
      rw [axiomsOf_map, rulesOf_map]
      exact SWRL.entailsWithRules_nil_iff _ _ _ _)⟩

end Free

/-! ## Documents with rules -/

section Rules

variable {c : ResolvedOFNClosure}

/-- The conditions of the theorems about the fast rule checks: a real-free ontology, real-safe
    built-ins and, for `fastProvable`, an exact concrete grounding. -/
def openProvable (c : ResolvedOFNClosure) : Bool :=
  c.ontology.realFree && SWRL.rulesRealSafeBuiltins c.rules

def fastProvable (c : ResolvedOFNClosure) : Bool :=
  openProvable c && SWRL.concreteGroundingExact c.ontology c.rules

/-- The ontology alone has no model, by saturation. -/
def baseInconsistent (c : ResolvedOFNClosure) :
    Option (Proved (Claim.consistency c false).Holds) :=
  if h : Classifiers.isOntologyInconsistentBySat c.ontology = true then
    some (.yes (inconsistent_holds fun hs => Classifiers.isOntologyInconsistentBySat_unsat h
      ((satisfiable_real_iff_all _).mpr (by
        obtain ⟨i, a, ho, _⟩ := hs
        exact ⟨i, a, ho⟩))))
  else none

/-- The search over the data values rules read (`none`: undecided). -/
def consOpen (c : ResolvedOFNClosure) : Option (ConsAnswer c) :=
  match h : SWRL.decideOpenRules? c.ontology (ruleInds c) c.rules with
  | .ok (some b, _) => some ⟨b, .when (openProvable c) fun hp =>
      have hp := Bool.and_eq_true_iff.mp hp
      SWRL.decideOpenRules_sound hp.1 hp.2 h⟩
  | _ => none

/-- A model kept from an earlier check; its use in a proof needs `fastProvable`. -/
def KeptModel (c : ResolvedOFNClosure) := { w : SWRL.FastWitness //
  fastProvable c = true → SWRL.WitnessValid c.ontology c.rules w.namedInds w }

/-- The fast rule check, with its model. -/
def consFast (c : ResolvedOFNClosure) :
    Except String (Option (ConsAnswer c × List (KeptModel c))) :=
  match h : SWRL.decideWithSWRLFastWitness? c.ontology (ruleInds c) c.rules with
  | .ok (some b, w?) =>
    let models : List (KeptModel c) := match b, w?, h with
      | true, some w, h => [⟨w, fun hp => by
          have hp := Bool.and_eq_true_iff.mp hp
          have hq := Bool.and_eq_true_iff.mp hp.1
          have hv := SWRL.witnessValid_of_fastWitness hq.1 hq.2 hp.2 h
          have := hv.1
          rw [this]; exact hv⟩]
      | _, _, _ => []
    .ok (some (⟨b, .when (fastProvable c) fun hp =>
      have hp := Bool.and_eq_true_iff.mp hp
      have hq := Bool.and_eq_true_iff.mp hp.1
      SWRL.decideWithSWRLFastWitness_sound hq.1 hq.2 hp.2 h⟩, models))
  | .ok (none, _) => .ok none
  | .error e => .error e

/-- Consistency by rule-aware classification. -/
def consRules (c : ResolvedOFNClosure) (w : Nat) (strategy : Strategy) (prof : SWRLProfile) :
    Except String (ConsAnswer c × String) :=
  match h : SWRL.decideWithRulesClassify c.ontology
      (c.declarations ++ SWRL.queryDecls (.subClassOf (.named thing) (.named thing))) c.rules w
      strategy prof [] with
  | .ok (b, e, true) => .ok (⟨b, .yes (by
      have := SWRL.decideWithRulesClassify_sound (fun a ha => by cases ha) h
      exact this)⟩, e)
  | .ok (b, e, false) => .ok (⟨b, .no⟩, e)
  | .error err => .error err

/-- A query by the search over the data values rules read. -/
def queryOpen (c : ResolvedOFNClosure) (q : Axiom) : Option (QueryAnswer c q) :=
  (withEq (SWRL.entailsFastDataCegar? c.ontology c.rules (SWRL.declaredInds c.declarations) q)).map
    fun ⟨v, h⟩ => ⟨v, .when (openProvable c && q.realFree) fun hp =>
      have hp := Bool.and_eq_true_iff.mp hp
      have ho := Bool.and_eq_true_iff.mp hp.1
      SWRL.entailsFastDataCegar_sound ho.1 ho.2 hp.2 h⟩

/-- A query by the fast rule check, reusing a consistency answer and kept models. Named
    subsumptions the ontology alone entails are answered first. -/
def queryFast (c : ResolvedOFNClosure) (q : Axiom) (known : Option (Proved (SatC c)) := none)
    (kept : List (KeptModel c) := []) : Option (QueryAnswer c q) × List (KeptModel c) :=
  let ws := kept.map (·.val)
  let inScope := (SWRL.axiomNamedInds q).all (ruleInds c).contains
  let known? := known.filter fun _ => inScope
  let r := SWRL.entailsFastPool? c.ontology c.rules (SWRL.declaredInds c.declarations) q
    known?.isSome ws (lowerBound := SWRL.tboxEntails c.ontology)
  let ans := (withEq r.1).map fun ⟨v, h⟩ =>
    (⟨v, .when (fastProvable c && known?.all (·.verified)) fun hp => by
      have hp := Bool.and_eq_true_iff.mp hp
      have hf := Bool.and_eq_true_iff.mp hp.1
      have hq := Bool.and_eq_true_iff.mp hf.1
      refine SWRL.entailsFastPool_sound hq.1 hq.2 hf.2 (fun hk => ?_) (fun w hw => ?_)
        (fun hl => SWRL.tboxEntails_sound hl _ _) h
      · obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.mp hk
        have hv : p.verified = true := by simpa [hp'] using hp.2
        have hin : inScope = true := (Option.filter_eq_some_iff.mp hp').2
        refine Materialize.satisfiableWithRules_names_mono (fun x hx => ?_) (p.proof hv)
        simp only [inScope, List.all_eq_true, List.contains_iff_mem] at hin
        simp only [ruleInds, SWRL.collectNamedIndividuals, List.mem_eraseDups, List.mem_append,
          List.append_nil] at hx hin ⊢
        rcases hx with hx | hx | hx
        · exact .inl hx
        · exact .inr hx
        · exact hin x hx
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
        exact k.property hp.1⟩ : QueryAnswer c q)
  let new : List (KeptModel c) := r.2.attach.map fun ⟨w, hw⟩ => ⟨w, fun hf => by
    have hf := Bool.and_eq_true_iff.mp hf
    have hq := Bool.and_eq_true_iff.mp hf.1
    exact SWRL.entailsFastPool_models hq.1 hq.2 hf.2 w hw⟩
  (ans, new)

/-- A query by rule-aware consistency. -/
def queryRules (c : ResolvedOFNClosure) (q : Axiom) (w : Nat) (strategy : Strategy)
    (prof : SWRLProfile) : Except String (QueryAnswer c q × String) :=
  match h : SWRL.entailsWithRulesClassify c.ontology c.declarations c.rules q w strategy prof with
  | .ok (v, e, true) => .ok (⟨v, .yes (SWRL.entailsWithRulesClassify_sound h)⟩, e)
  | .ok (v, e, false) => .ok (⟨v, .no⟩, e)
  | .error err => .error err

theorem classifiedClasses_rules (hr : c.rules ≠ []) :
    classifiedClasses c = SWRL.ruleOutputClasses c.ontology c.declarations c.rules :=
  if_neg (by simpa using hr)

theorem ruleInds_nil : ruleInds c =
    SWRL.collectNamedIndividuals c.ontology c.rules (SWRL.declaredInds c.declarations) := by
  simp [ruleInds]

/-- The names of the rules add no individual to those the rules range over. -/
theorem ruleInds_allDecls : ruleInds c =
    SWRL.collectNamedIndividuals c.ontology c.rules (SWRL.declaredInds (allDecls c)) := by
  rw [ruleInds_nil, allDecls, Materialize.collectNamedIndividuals_ruleDecls]

/-- Whether every name of `xs` is in `ys`. -/
def covers (xs ys : List IRI) : Bool :=
  let s := ys.foldl (init := ({} : Std.HashSet IRI)) fun s y => s.insert y
  xs.all s.contains

theorem covers_sound {xs ys : List IRI} (h : covers xs ys = true) : ∀ x ∈ xs, x ∈ ys := by
  have key : ∀ (l : List IRI) (s : Std.HashSet IRI) (x : IRI),
      x ∈ l.foldl (init := s) (fun s y => s.insert y) → x ∈ s ∨ x ∈ l := by
    intro l
    induction l with
    | nil => exact fun s x h => .inl h
    | cons a l ih =>
      intro s x h
      rcases ih _ x h with h | h
      · rcases Std.HashSet.mem_insert.mp h with h | h
        · exact .inr (by simp [(beq_iff_eq.mp h).symm])
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
  intro x hx
  exact (key ys {} x (Std.HashSet.contains_iff_mem.mp (List.all_eq_true.mp h x hx))).elim
    (fun h => by simp at h) id

theorem mem_ruleOutputClasses {x : IRI} (h : x ∈ classifiedClasses c) :
    x ∈ SWRL.ruleOutputClasses c.ontology c.declarations c.rules := by
  by_cases hr : c.rules = []
  · unfold classifiedClasses at h
    rw [if_pos (by simp [hr])] at h
    exact List.mem_eraseDups.mpr (List.mem_append_left _ h)
  · rwa [← classifiedClasses_rules hr]

def classesOpen (c : ResolvedOFNClosure) (hr : c.rules ≠ []) (w : Nat) (strategy : Strategy) :
    Option (ClassesAnswer c) :=
  (withEq (OpenServices.openClassify c.ontology c.declarations c.rules w strategy)).map
    fun ⟨h, hc⟩ => ⟨classAnswer c h w, .yes (by
      rw [classAnswer_eq]
      simp only [Claim.Holds, SatC, EntC, classifiedClasses_rules hr, ruleInds_nil, List.nil_append]
      exact OpenServices.openClassify_answer hc)⟩

/-- The classification of a document without models. -/
def classesInconsistent (c : ResolvedOFNClosure) (w : Nat)
    (p : Proved (Claim.consistency c false).Holds) : ClassesAnswer c :=
  ⟨classAnswer c (SWRL.inconsistentOver
      (Classification.collectNamedClasses c.ontology c.declarations)) w, p.imp fun h => by
    rw [classAnswer_eq]
    refine SWRL.HierarchyCorrectR.answer (h := SWRL.inconsistentOver _) ⟨fun _ hs => ?_, fun h => ?_⟩
    · exact absurd (h.mpr hs) (by simp)
    · cases h⟩

def classesRules (c : ResolvedOFNClosure) (hr : c.rules ≠ []) (w : Nat) (profilePairs : Bool)
    (strategy : Strategy) (prof : SWRLProfile) : Except String (ClassesAnswer c × String) :=
  match h : SWRL.classifyWithRulesV c.ontology c.declarations c.rules w profilePairs strategy prof with
  | .ok (hier, e, true) => .ok (⟨classAnswer c hier w, .yes (by
      rw [classAnswer_eq]
      simp only [Claim.Holds, SatC, EntC, classifiedClasses_rules hr, ruleInds_nil, List.nil_append]
      exact SWRL.classifyWithRulesV_answer h)⟩, e)
  | .ok (hier, e, false) => .ok (⟨classAnswer c hier w, .no⟩, e)
  | .error err => .error err

/-! ### Realization -/

abbrev RealizeAnswer (c : ResolvedOFNClosure) :=
  (r : Classification.RealizationResult) × Proved (Claim.realization c r).Holds

def realizeInconsistent (c : ResolvedOFNClosure) (p : Proved (Claim.consistency c false).Holds) :
    RealizeAnswer c :=
  ⟨{ consistent := false, individuals := [], entries := [] }, p.imp fun h =>
    ⟨classifiedClasses c, ruleInds c, fun _ => id, fun _ => id, fun _ hs => absurd (h.mpr hs) (by simp), fun h => by cases h⟩⟩

def realizeOpen (c : ResolvedOFNClosure) (w : Nat) (strategy : Strategy) :
    Option (RealizeAnswer c) :=
  (withEq (OpenServices.openRealize c.ontology c.declarations c.rules w strategy)).map
    fun ⟨r, h⟩ => ⟨r, .yes ⟨_, _, fun _ => mem_ruleOutputClasses, fun _ hx => ruleInds_nil ▸ hx, by
      simp only [SatC, EntC, ruleInds_nil, List.nil_append]; exact OpenServices.openRealize_correct h⟩⟩

/-- A lowering of the rules, with the call that made it. -/
structure Lowered (c : ResolvedOFNClosure) (boundedOnly : Bool) where
  ont : Ontology
  prov : List (Axiom × SWRL.SWRLRule)
  guard? : Option IRI
  bounded : Bool
  eq : Materialize.lowerForServices c.ontology (allDecls c) c.rules boundedOnly =
    .ok (ont, prov, guard?, bounded)

def lower (c : ResolvedOFNClosure) (boundedOnly : Bool) : Except String (Lowered c boundedOnly) :=
  match h : Materialize.lowerForServices c.ontology (allDecls c) c.rules boundedOnly with
  | .ok (o, prov, g, b) => .ok ⟨o, prov, g, b, h⟩
  | .error e => .error e

def Lowered.exact {boundedOnly : Bool} (L : Lowered c boundedOnly) : Bool :=
  Materialize.loweringExact c.ontology c.rules L.guard? L.bounded

/-- Whether the lowering names every class and individual of the document and its rules. -/
def Lowered.covered {boundedOnly : Bool} (L : Lowered c boundedOnly) : Bool :=
  covers (classifiedClasses c) (Classifiers.collectOutputClasses L.ont (allDecls c) L.guard?) &&
    covers (ruleInds c) (Classification.collectNamedIndividuals L.ont (allDecls c))

/-- Realization, rule-free or over a lowering of the rules. -/
def realizeLowered {boundedOnly : Bool} (L : Lowered c boundedOnly) (w : Nat)
    (strategy : Strategy) : Option (RealizeAnswer c) :=
  (withEq (Materialize.realizeLowered c.ontology (allDecls c) c.rules L.ont L.guard? boundedOnly
    L.bounded w strategy)).map fun ⟨r, h⟩ => ⟨r, .when (L.exact && L.covered) fun he => ⟨_, _,
      covers_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).2).1,
      covers_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).2).2, by
      replace he := (Bool.and_eq_true_iff.mp he).1
      simp only [SatC, EntC, ruleInds_allDecls, List.nil_append]
      exact Materialize.realizeLowered_correct L.eq he h⟩⟩

/-! ### Materialization -/

def matSafe (c : ResolvedOFNClosure) (opts : Materialize.MaterializeOptions) (w : Nat)
    (strategy : Strategy) : Option (MatAnswer c opts) :=
  (withEq (Materialize.materializeDLSafeSWRLPipeline c.ontology (allDecls c) c.rules opts w
    strategy)).map fun ⟨res, h⟩ => matOf res true res.assertionsComplete true
      (fun _ hb => by
        simp only [SatC, ruleInds_allDecls, List.nil_append]
        exact (Materialize.materializeDLSafeSWRL_sound_complete h).1 hb)
      (fun _ hb => by
        obtain ⟨h1, h2, h3, h4⟩ := (Materialize.materializeDLSafeSWRL_sound_complete h).2 hb
        simp only [Claim.Holds, SatC, EntC, ruleInds_allDecls, List.nil_append]
        exact ⟨h1, h2, fun _ => h3, h4⟩)

def matOpen (c : ResolvedOFNClosure) (opts : Materialize.MaterializeOptions) (w : Nat)
    (strategy : Strategy) : Option (MatAnswer c opts) :=
  (withEq (OpenServices.openMaterialize c.ontology (allDecls c) c.rules opts w strategy)).map
    fun ⟨res, h⟩ => matOf res true false true
      (fun _ hb => by
        simp only [SatC, ruleInds_allDecls, List.nil_append]
        exact (OpenServices.openMaterialize_correct h).1 hb)
      (fun _ hb => by
        obtain ⟨h1, h2, h3⟩ := (OpenServices.openMaterialize_correct h).2 hb
        simp only [Claim.Holds, SatC, EntC, ruleInds_allDecls, List.nil_append]
        exact ⟨h1, h2, fun _ => h3, fun h => by cases h⟩)

def matCertified (c : ResolvedOFNClosure) (opts : Materialize.MaterializeOptions) (w : Nat)
    (strategy : Strategy) : Option (MatAnswer c opts) :=
  (withEq (MaterializeCertify.materializeCertified c.ontology (allDecls c) c.rules opts w
    strategy)).map fun ⟨res, h⟩ => matOf res true false true
      (fun _ hb => by
        have := (MaterializeCertify.materializeCertified_sound_complete h).1
        rw [hb] at this; cases this)
      (fun _ _ => by
        obtain ⟨-, h1, h2, h3⟩ := MaterializeCertify.materializeCertified_sound_complete h
        simp only [Claim.Holds, SatC, EntC, ruleInds_allDecls, List.nil_append]
        exact ⟨h1, h2, fun _ => h3, fun h => by cases h⟩)

/-- Complete the property assertions of an answer that does not have them all
    (`AssertionFill.complete`). -/
def MatAnswer.fill {opts : Materialize.MaterializeOptions} : MatAnswer c opts → MatAnswer c opts
  | .facts axs core false p =>
    let d := Observability.timed "materialize.assertions"
      (fun _ => AssertionFill.complete (ruleInds c) c.ontology (allDecls c) c.rules opts axs)
      (fun d => [("added", .nat d.1.length), ("complete", .bool d.2)])
    .facts (axs ++ d.1) core d.2 (p.imp fun h => ⟨h.1,
      fun ax hax => (List.mem_append.mp hax).elim (h.2.1 ax) (AssertionFill.complete_sound ax),
      fun hc => AssertionFill.core_mono (h.2.2.1 hc), fun ha => AssertionFill.complete_correct ha⟩)
  | m => m

theorem mem_selectSubProperties {opts : Materialize.MaterializeOptions} {a l : List Axiom}
    {ax : Axiom} (h : ax ∈ Materialize.selectSubProperties opts a l) : ax ∈ l := by
  unfold Materialize.selectSubProperties at h
  dsimp only at h
  split at h <;> split at h
  · exact h
  · exact Materialize.mem_directBy h
  · exact Materialize.mem_directBy h
  · exact Materialize.mem_directBy (Materialize.mem_directBy h)

/-- The elements of `l` that pass `check`. -/
def keepChecked (check : Axiom → Except String Bool) :
    (l : List Axiom) → Except String { l' : List Axiom // ∀ a ∈ l', a ∈ l }
  | [] => .ok ⟨[], fun _ h => h⟩
  | a :: l => do
    let b ← check a
    let ⟨r, hr⟩ ← keepChecked check l
    return if b then
        ⟨a :: r, fun x hx => (List.mem_cons.mp hx).elim (· ▸ .head _) fun h => .tail _ (hr x h)⟩
      else ⟨r, fun x hx => .tail _ (hr x hx)⟩

/-- Facts inferred over a lowering of the rules. `subData` are the sub-data-property axioms, by a
    theorem from the lowering when `subProved`; `recheck` decides facts the bounded reduction does
    not transfer. Only soundness is claimed. -/
def matLowered {boundedOnly : Bool} (L : Lowered c boundedOnly)
    (opts : Materialize.MaterializeOptions) (w : Nat) (strategy : Strategy)
    (subData : Unit → Except String { r : List Axiom × Bool // r.2 = true →
      Satisfiable realDatatypeMap L.ont → ∀ ax ∈ r.1, Entails realDatatypeMap L.ont [ax] })
    (recheck : Axiom → Except String Bool) : Option (Except String (MatAnswer c opts)) :=
  (withEq (Materialize.materializeLoweredRules c.ontology (allDecls c) c.rules L.ont L.guard?
    boundedOnly L.bounded opts w strategy)).map fun ⟨res, h⟩ =>
    if hc : res.consistent = true then do
      let ⟨(sub, subProved), hsub⟩ ← subData ()
      let keep : Axiom → Bool := fun ax => match L.guard? with
        | some g => !SWRL.axiomHasClass g ax
        | none => true
      let fresh := Materialize.filterFreshInferred c.ontology (res.inferredAxioms ++ sub) keep
      let ⟨fresh, hfresh⟩ ← if L.bounded then
          keepChecked (fun ax => if Materialize.boundedTransfers ax then .ok true else recheck ax) fresh
        else pure ⟨fresh, fun _ h => h⟩
      let out := Materialize.selectSubProperties opts c.ontology fresh
      -- Every written axiom must be one the theorem covers.
      let covered := out.all (Materialize.loweredTransfers L.guard? L.bounded)
      return .facts out false false (.when (L.exact && subProved && covered) fun hv => by
        simp only [Bool.and_eq_true] at hv
        obtain ⟨⟨he, hp⟩, hcov⟩ := hv
        have ht := Materialize.materializeLoweredRules_sound L.eq he h
        simp only [Claim.Holds, SatC, EntC, ruleInds_allDecls, List.nil_append]
        refine ⟨ht.2.1 hc, fun ax hax => ?_, fun h => (by cases h), fun h => (by cases h)⟩
        refine ht.2.2 ax (List.all_eq_true.mp hcov ax hax) ?_
        rcases List.mem_append.mp (Materialize.mem_filterFreshInferred
          (hfresh ax (mem_selectSubProperties hax))) with hx1 | hx1
        · exact .inl ⟨hc, hx1⟩
        · by_cases hs : Satisfiable realDatatypeMap L.ont
          · exact .inr (hsub hp hs ax hx1)
          · exact .inr fun i hi => absurd ⟨i, hi⟩ hs)
    else
      .ok (.inconsistent (.when L.exact fun he => inconsistent_holds (by
        simp only [SatC, ruleInds_allDecls, List.nil_append]
        exact (Materialize.materializeLoweredRules_sound L.eq he h).1 (by simpa using hc))))

/-! ### Justifications -/

/-- A document with a model has no justification of inconsistency. -/
theorem explain_consistent (h : SatC c) :
    (Claim.explainInconsistency c ⟨false, [], true⟩).Holds := by
  have h0 : (false = true ↔ ¬ SatC c) := ⟨fun h => (nomatch h), fun h' => absurd h h'⟩
  refine ⟨h0, fun _ h => (nomatch h), .nil, fun _ J hJ => absurd ?_ hJ.2.1⟩
  obtain ⟨i, hi⟩ := h
  refine ⟨i, Justification.modelsWithRules_of_subset hJ.1 ?_⟩
  rw [Justification.axiomsOf_sourcesOf, Justification.rulesOf_sourcesOf]
  exact hi

def explainInconsistencyRules (c : ResolvedOFNClosure) (limit : Option Nat) (w : Nat) :
    Option (InconsistencyExplained c) :=
  (withEq (Justification.explainRuleInconsistency c.ontology c.declarations c.rules limit w)).map
    fun ⟨r, h⟩ => ⟨r, .yes (by
      obtain ⟨h0, h1, h2, h3, -⟩ := Justification.explainRuleInconsistency_correct h
      simp only [Claim.Holds, SatC, JustSpec, ruleInds_nil, List.nil_append]
      exact ⟨h0, h1, h2, h3⟩)⟩

def explainEntailmentRules (c : ResolvedOFNClosure) (q : Axiom) (limit : Option Nat) (w : Nat) :
    Option (EntailmentExplained c q) :=
  (withEq (Justification.explainRuleEntailment c.ontology c.declarations c.rules q limit w)).map
    fun ⟨r, h⟩ => ⟨r, .yes (by
      obtain ⟨h0, h1, h2, h3, -⟩ := Justification.explainRuleEntailment_correct h
      exact ⟨h0, h1, h2, h3⟩)⟩

end Rules

/-! ## Conclusion ontologies

The conclusion is split into groups that share no anonymous individual; each group is one query
axiom, the group itself or its roll-up. -/

section Conclusion

variable {c : ResolvedOFNClosure}

/-- The document with the individuals of a conclusion declared, so that its rules apply to them. -/
def withInds (c : ResolvedOFNClosure) (N : List IRI) : ResolvedOFNClosure :=
  if c.rules.isEmpty then c
  else { c with declarations := c.declarations ++ N.map (⟨.namedIndividual, ·⟩) }

theorem modelC_withInds {N E : List IRI} (hE : ∀ x ∈ E, x ∈ N)
    (i : Interpretation realDatatypeMap) : ModelC (withInds c N) E i ↔ ModelC c N i := by
  by_cases hr : c.rules = []
  · have h : withInds c N = c := by simp [withInds, hr]
    rw [h]
    simp only [ModelC, hr, SWRL.modelsWithRules, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
  · have hmem : ∀ x, x ∈ ruleInds (withInds c N) E ↔ x ∈ ruleInds c N := by
      intro x
      have hd : (withInds c N).ontology = c.ontology ∧ (withInds c N).rules = c.rules ∧
          (withInds c N).declarations = c.declarations ++ N.map (⟨.namedIndividual, ·⟩) := by
        simp [withInds, hr]
      have hN : SWRL.declaredInds (N.map (⟨.namedIndividual, ·⟩)) = N := by
        simp [SWRL.declaredInds, List.filterMap_map, Function.comp_def]
      have hD : SWRL.declaredInds (c.declarations ++ N.map (⟨.namedIndividual, ·⟩)) =
          SWRL.declaredInds c.declarations ++ N := by
        conv => rhs; rw [← hN]
        simp only [SWRL.declaredInds, List.filterMap_append]
      simp only [ruleInds, hd.1, hd.2.1, hd.2.2, hD, SWRL.collectNamedIndividuals,
        List.mem_eraseDups, List.mem_append]
      constructor
      · rintro (h | (h | h) | h)
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact .inr (.inr (hE x h))
      · rintro (h | h | h)
        · exact .inl h
        · exact .inr (.inl (.inl h))
        · exact .inr (.inl (.inr h))
    have ho : (withInds c N).ontology = c.ontology ∧ (withInds c N).rules = c.rules := by
      simp [withInds, hr]
    simp only [ModelC, SWRL.modelsWithRules, ho.1, ho.2]
    exact exists_congr fun a => and_congr Iff.rfl (forall_congr' fun r => imp_congr Iff.rfl
      (SWRL.satisfiesDLSafeRule_names_congr _ hmem _ r))

/-! ### Queries about anonymous individuals -/

/-- The document with `add`, its rules applied to the individuals `N` too. -/
def withAxioms (c : ResolvedOFNClosure) (N : List IRI) (add : Ontology) : ResolvedOFNClosure :=
  { c with ontology := add ++ c.ontology
           declarations := c.declarations ++ N.map (⟨.namedIndividual, ·⟩) }

theorem satC_withAxioms {N : List IRI} {add : Ontology}
    (h : ∀ x ∈ add.flatMap SWRL.axiomNamedInds, x ∈ N) :
    SatC (withAxioms c N add) ↔ SatC c N add := by
  have hN : SWRL.declaredInds (N.map (⟨.namedIndividual, ·⟩)) = N := by
    simp [SWRL.declaredInds, List.filterMap_map, Function.comp_def]
  have hD : SWRL.declaredInds (c.declarations ++ N.map (⟨.namedIndividual, ·⟩)) =
      SWRL.declaredInds c.declarations ++ N := by
    conv => rhs; rw [← hN]
    simp only [SWRL.declaredInds, List.filterMap_append]
  have hm : ∀ x, x ∈ ruleInds (withAxioms c N add) ↔ x ∈ ruleInds c N := by
    intro x
    simp only [ruleInds, withAxioms, hD, SWRL.collectNamedIndividuals, List.mem_eraseDups,
      List.flatMap_append, List.mem_append, List.append_nil]
    constructor
    · rintro (((h' | h') | h') | h' | h')
      · exact .inr (.inr (h x h'))
      · exact .inl (.inl h')
      · exact .inl (.inr h')
      · exact .inr (.inl h')
      · exact .inr (.inr h')
    · rintro ((h' | h') | h' | h')
      · exact .inl (.inl (.inr h'))
      · exact .inl (.inr h')
      · exact .inr (.inl h')
      · exact .inr (.inr h')
  exact ⟨Materialize.satisfiableWithRules_names_mono fun x => (hm x).mpr,
    Materialize.satisfiableWithRules_names_mono fun x => (hm x).mp⟩

/-- That some individual is a `C` follows exactly when the document has no model without one. -/
theorem entC_someone {N : List IRI} {q : Axiom} {C : ClassExpr} {d l : String}
    (hk : ConclusionEntailment.classAnonKeys C = [])
    (hm : ∀ i : Interpretation realDatatypeMap,
      models i [q] ↔ models i [.classAssertion C (.anonymous d l)]) :
    EntC c N [q] ↔ ¬ SatC c N [.subClassOf (.named thing) (.complement C)] := by
  have free : ∀ (i : Interpretation realDatatypeMap) (a b : String → String → i.Object) x,
      classHolds (i.withAnonymous a) x C ↔ classHolds (i.withAnonymous b) x C := fun i a b x =>
    ConclusionEntailment.class_agree i x fun p hp => by rw [hk] at hp; cases hp
  constructor
  · rintro hent ⟨i, assign, ho, hr⟩
    obtain ⟨a, ha⟩ := (hm i).mp (hent i ⟨assign, fun x hx => ho x (.tail _ hx), hr⟩)
    exact ho _ (.head _) (a d l) ((i.withAnonymous assign).thingExt _)
      ((free i a assign _).mp (ha _ (.head _)))
  · rintro hns i ⟨assign, ho, hr⟩
    refine Classical.byContradiction fun hq => hns ⟨i, assign, fun x hx => ?_, hr⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · refine fun x _ hC => hq ((hm i).mpr ⟨fun _ _ => x, fun ax hax => ?_⟩)
      rw [List.mem_singleton.mp hax]
      exact (free i assign _ x).mp hC
    · exact ho x hx

/-- A query about anonymous individuals, rolled up into one class `C`: some individual is a `C`.
    It follows exactly when the document with `Thing ⊑ ¬C` has no model. `decide` is any
    consistency check. -/
def queryAnonymous (c : ResolvedOFNClosure) (q : Axiom)
    (decide : (c' : ResolvedOFNClosure) → Except String (ConsAnswer c' × String)) :
    Option (Except String (QueryAnswer c q × String)) :=
  let N := SWRL.axiomNamedInds q
  match h : ConclusionEntailment.rollUpGroup? [q] with
  | some (.classAssertion C (.anonymous d l)) =>
    let neg : Axiom := .subClassOf (.named thing) (.complement C)
    if hc : ((ConclusionEntailment.classAnonKeys C).isEmpty &&
        (SWRL.axiomNamedInds neg).all N.contains) = true then
      have hs0 : SatC (withAxioms c N []) ↔ SatC c N := satC_withAxioms fun _ h => by cases h
      have hsn : SatC (withAxioms c N [neg]) ↔ ¬ EntC c N [q] := by
        have hc := Bool.and_eq_true_iff.mp hc
        rw [entC_someone (List.isEmpty_iff.mp hc.1)
          fun i => ConclusionEntailment.rollUpGroup?_models i h, Classical.not_not]
        exact satC_withAxioms fun x hx => by
          simpa using List.all_eq_true.mp hc.2 x (by simpa using hx)
      have hsq : SatC (withAxioms c N [q]) ↔ SatC c N [q] :=
        satC_withAxioms fun x hx => by simpa using hx
      some (do
        let (⟨b0, p0⟩, e0) ← decide (withAxioms c N [])
        match b0, p0 with
        | false, p0 => return (⟨.inconsistent, p0.imp fun h hs => not_satC h (hs0.mpr hs)⟩, e0)
        | true, p0 =>
        let (⟨bn, pn⟩, en) ← decide (withAxioms c N [neg])
        match bn, pn with
        | false, pn => return (⟨.entailed, (p0.and pn).imp fun h => ⟨hs0.mp (h.1.mp rfl),
            Classical.not_not.mp fun hn => not_satC h.2 (hsn.mpr hn)⟩⟩, en)
        | true, pn =>
        let (⟨bq, pq⟩, eq) ← decide (withAxioms c N [q])
        match bq, pq with
        | false, pq => return (⟨.refuted, (p0.and pq).imp fun h => ⟨hs0.mp (h.1.mp rfl),
            fun hq => not_satC h.2 (hsq.mpr hq)⟩⟩, eq)
        | true, pq => return (⟨.independent, (pq.and pn).imp fun h =>
            ⟨hsq.mp (h.1.mp rfl), hsn.mp (h.2.mp rfl)⟩⟩, eq))
    else none
  | _ => none

/-- A group of a conclusion and the query that decides it. -/
structure Group (q : Ontology) where
  axs : Ontology
  query : Axiom
  rolled : Bool
  models_iff : ∀ i : Interpretation realDatatypeMap, models i axs ↔ models i [query]
  inds : ∀ x ∈ SWRL.axiomNamedInds query, x ∈ q.flatMap SWRL.axiomNamedInds

/-- The query of a group: its roll-up when it mentions anonymous individuals, else its axiom. -/
def Group.of? (q g : Ontology) : Option (Group q) :=
  let mk := fun (ax : Axiom) (rolled : Bool)
      (h : ∀ i : Interpretation realDatatypeMap, models i g ↔ models i [ax]) =>
    if hi : (SWRL.axiomNamedInds ax).all (q.flatMap SWRL.axiomNamedInds).contains = true then
      some (⟨g, ax, rolled, h, fun x hx => by
        simpa using List.all_eq_true.mp hi x hx⟩ : Group q)
    else none
  match h : ConclusionEntailment.rollUpGroup? g with
  | some ax => if g.length == 1 && (ConclusionEntailment.ontAnonKeys g).isEmpty then
      match g, h, mk with
      | [a], _, mk => mk a false fun _ => Iff.rfl
      | _, _, _ => none
    else mk ax true fun i => ConclusionEntailment.rollUpGroup?_models i h
  | none => match g, mk with
    | [a], mk => mk a false fun _ => Iff.rfl
    | _, _ => none

/-- An answer for a group. -/
structure GroupAnswer (c : ResolvedOFNClosure) (q : Ontology) where
  group : Group q
  answer : QueryAnswer (withInds c (q.flatMap SWRL.axiomNamedInds)) group.query

variable {q : Ontology}

/-- What a query's verdict says about a group of the conclusion. -/
def GroupAnswer.Spec (c : ResolvedOFNClosure) (q g : Ontology) (v : InclusionVerdict) : Prop :=
  let N := q.flatMap SWRL.axiomNamedInds
  match v with
  | .entailed => SatC c N ∧ EntC c N g
  | .refuted => SatC c N ∧ ¬ ∃ i, ModelC c N i ∧ models i g
  | .independent => (∃ i, ModelC c N i ∧ models i g) ∧ ¬ EntC c N g
  | .inconsistent => ¬ SatC c N

/-- Neither the document nor its rules name an anonymous individual from a document (the first part
    of its name) that `q` uses. -/
def apart (c : ResolvedOFNClosure) (q : Axiom) : Bool :=
  ((ConclusionEntailment.axiomAnonKeys q).map Prod.fst).all fun d =>
    !((ConclusionEntailment.ontAnonKeys c.ontology).map Prod.fst).contains d &&
      !(c.rules.flatMap SWRL.ruleAnonDocs).contains d

/-- The query's proof carries over to the group. A negative verdict needs a query without anonymous
    individuals the document or its rules also name: those would be shared. -/
def GroupAnswer.proved (a : GroupAnswer c q) :
    Proved (GroupAnswer.Spec c q a.group.axs a.answer.1) :=
  ⟨a.answer.2.verified && (a.answer.1 == .entailed || a.answer.1 == .inconsistent ||
      apart c a.group.query), fun hv => by
    obtain ⟨g, v, p⟩ := a
    obtain ⟨hv, hk⟩ := Bool.and_eq_true_iff.mp hv
    have h := p.proof hv
    have hM := modelC_withInds (c := c) g.inds
    have hsat : SatC (withInds c (q.flatMap SWRL.axiomNamedInds)) (SWRL.axiomNamedInds g.query) ↔
        SatC c (q.flatMap SWRL.axiomNamedInds) := exists_congr hM
    have hent : EntC (withInds c (q.flatMap SWRL.axiomNamedInds)) (SWRL.axiomNamedInds g.query)
          [g.query] ↔ EntC c (q.flatMap SWRL.axiomNamedInds) g.axs :=
      forall_congr' fun i => imp_congr (hM i) (g.models_iff i).symm
    -- Apart from the document, the query's anonymous individuals can be assigned on their own.
    have hboth : apart c g.query = true →
        (SatC (withInds c (q.flatMap SWRL.axiomNamedInds)) (SWRL.axiomNamedInds g.query)
          [g.query] ↔ ∃ i, ModelC c (q.flatMap SWRL.axiomNamedInds) i ∧ models i g.axs) := by
      intro hk
      refine exists_congr fun i => ?_
      rw [← hM i, g.models_iff i]
      constructor
      · rintro ⟨s, ho, hr⟩
        exact ⟨⟨s, fun a ha => ho a (.tail _ ha), hr⟩, s, fun a ha => by
          rw [List.mem_singleton.mp ha]; exact ho _ (.head _)⟩
      · rintro ⟨⟨s, ho, hr⟩, s', hq⟩
        have hO : (withInds c (q.flatMap SWRL.axiomNamedInds)).ontology = c.ontology ∧
            (withInds c (q.flatMap SWRL.axiomNamedInds)).rules = c.rules := by
          unfold withInds; split <;> exact ⟨rfl, rfl⟩
        have hk := fun d hd => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hk d hd))
        let K := (ConclusionEntailment.axiomAnonKeys g.query).map Prod.fst
        let m : String → String → i.Object := fun d l => if d ∈ K then s' d l else s d l
        have hm : ∀ d, d ∉ K → ∀ l, s d l = m d l := fun d hd l => (if_neg hd).symm
        refine ⟨m, fun a ha => ?_, fun r hr' => ?_⟩
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact (ConclusionEntailment.axiomHolds_agree i fun p hp =>
              (if_pos (List.mem_map_of_mem hp)).symm).mp (hq _ (List.mem_singleton_self _))
          · refine (ConclusionEntailment.axiomHolds_agree i fun p hp => hm _ (fun hd => ?_) _).mp
              (ho a ha)
            have := (hk _ hd).1
            simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
            exact this (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨a, hO.1 ▸ ha, hp⟩))
        · refine (SWRL.satisfiesDLSafeRule_withAnonymous_agree i fun d hd => hm d fun hd' => ?_).mp
            (hr r hr')
          have := (hk _ hd').2
          simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
          exact this (List.mem_flatMap.mpr ⟨r, hO.2 ▸ hr', hd⟩)
    cases v with
    | entailed => exact ⟨hsat.mp h.1, hent.mp h.2⟩
    | refuted => exact ⟨hsat.mp h.1, fun h' => h.2 ((hboth (by simpa using hk)).mpr h')⟩
    | independent => exact ⟨(hboth (by simpa using hk)).mp h.1, fun h' => h.2 (hent.mpr h')⟩
    | inconsistent => exact fun h' => h (hsat.mpr h')⟩

abbrev ConclusionAnswer (c : ResolvedOFNClosure) (q : Ontology) :=
  (v : ConclusionVerdict) × Proved (Claim.conclusion c q v).Holds

/-- Combine the answers of all groups `gs` of the conclusion `q`. -/
def combineGroups {gs : List Ontology} (hs : ConclusionEntailment.splitChecked q gs = true)
    (as : List (GroupAnswer c q)) : Option (ConclusionAnswer c q) :=
  let mem := fun (a : GroupAnswer c q) => gs.contains a.group.axs
  have hsplit := fun i => ConclusionEntailment.models_iff_groups (dm := realDatatypeMap) i q gs hs
  match as.find? (·.answer.1 == .inconsistent) with
  | some ⟨g, ⟨.inconsistent, p⟩⟩ => some ⟨.inconsistent, (GroupAnswer.proved ⟨g, ⟨_, p⟩⟩).imp id⟩
  | some _ => none
  | none => match as.find? (·.answer.1 == .refuted) with
    | some ⟨g, ⟨.refuted, p⟩⟩ =>
      if hg : gs.contains g.axs = true then
        some ⟨.refuted, (GroupAnswer.proved ⟨g, ⟨_, p⟩⟩).imp fun h => ⟨h.1, fun ⟨i, hi, hq⟩ =>
          h.2 ⟨i, hi, (hsplit i).mp hq _ (List.contains_iff_mem.mp hg)⟩⟩⟩
      else none
    | some _ => none
    | none => match as.find? (·.answer.1 == .independent) with
      | some ⟨g, ⟨.independent, p⟩⟩ =>
        if hg : gs = [g.axs] then
          some ⟨.independent, (GroupAnswer.proved ⟨g, ⟨_, p⟩⟩).imp fun h => by
            have hq : ∀ i : Interpretation realDatatypeMap, models i q ↔ models i g.axs := fun i => by
              rw [hsplit i, hg]; simp
            exact ⟨h.1.imp fun i hi => ⟨hi.1, (hq i).mpr hi.2⟩, fun he => h.2 fun i hi =>
              (hq i).mp (he i hi)⟩⟩
        else if hg : gs.contains g.axs = true then
          some ⟨.notEntailed, (GroupAnswer.proved ⟨g, ⟨_, p⟩⟩).imp fun h he => h.2 fun i hi =>
            (hsplit i).mp (he i hi) _ (List.contains_iff_mem.mp hg)⟩
        else none
      | some _ => none
      | none =>
        -- Every group must be answered, and answered `entailed`.
        if hall : (!gs.isEmpty && gs.all fun g => as.any fun a => a.group.axs == g) = true then
          some ⟨.entailed, .when (as.all fun a => a.answer.1 == .entailed && a.proved.verified)
            fun hv => by
              have key : ∀ g ∈ gs, SatC c (q.flatMap SWRL.axiomNamedInds) ∧
                  EntC c (q.flatMap SWRL.axiomNamedInds) g := by
                intro g hg
                have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hall).2 g hg
                obtain ⟨a, ha, hag⟩ := List.any_eq_true.mp this
                have h2 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hv a ha)
                have h3 := a.proved.proof h2.2
                rw [beq_iff_eq.mp h2.1, beq_iff_eq.mp hag] at h3
                exact h3
              refine ⟨?_, fun i hi => (hsplit i).mpr fun g hg => (key g hg).2 i hi⟩
              cases gs with
              | nil => simp at hall
              | cons g _ => exact (key g (.head _)).1⟩
        else none

/-- A conclusion without logical axioms holds in every model. -/
def conclusionEmpty (hs : ConclusionEntailment.splitChecked q [] = true)
    (a : ConsAnswer (withInds c (q.flatMap SWRL.axiomNamedInds))) : ConclusionAnswer c q :=
  have hsat : SatC (withInds c (q.flatMap SWRL.axiomNamedInds)) ↔
      SatC c (q.flatMap SWRL.axiomNamedInds) :=
    exists_congr (modelC_withInds fun _ h => by cases h)
  match a with
  | ⟨true, p⟩ => ⟨.entailed, p.imp fun h => ⟨hsat.mp (h.mp rfl), fun i _ =>
      (ConclusionEntailment.models_iff_groups i q [] hs).mpr fun _ h => by cases h⟩⟩
  | ⟨false, p⟩ => ⟨.inconsistent, p.imp fun h hs => not_satC h (hsat.mpr hs)⟩

end Conclusion

end Sabrina.CLI
