import Proofs.Frontend.Preprocess.PropertyModule
import Sabrina.Procedures.Classification.CoupledClassifier
import Proofs.Procedures.Classification.SaturationClassifier
import Proofs.Frontend.Preprocess.BinaryAbsorption
import Proofs.Frontend.Preprocess.NominalAbsorption
import Proofs.Procedures.Classification.HierarchyBuild
import Proofs.Procedures.Classification.KnownPossible
import Proofs.Kernel.LocalModelCheck.Graph
import Proofs.Kernel.LocalModelCheck.CertCtx
import Proofs.Kernel.LocalModelCheck.Checker
import Proofs.Kernel.LocalModelCheck.SoundnessHelpers
import Proofs.Kernel.LocalModelCheck.Soundness
import Proofs.Kernel.RefutationCheck
import Proofs.Kernel.SaturationGraft
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Partition
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Reverse
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Forward
import Proofs.Procedures.Classification.CustomDatatypeSandwich

/-! Proofs about `Sabrina.Procedures.Classification.CoupledClassifier`. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.RoleAbsorption
open Sabrina.OWL2.BinaryAbsorption
open Sabrina.OWL2.NominalAbsorption
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification
open Sabrina.OWL2.SatGraph.Coupled
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
open Sabrina.OWL2.SROIQD.Termination.WiderData

private theorem mem_coupledBuildSigSet (namedClasses : List IRI) (b : IRI) :
    b ∈ buildSignatureSet namedClasses ↔ b ∈ namedClasses := by
  unfold buildSignatureSet
  rw [mem_buildSignatureSet_aux]
  simp

private theorem coupledSolveAndVerifyWave_fst (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool) (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (sig : Std.HashSet IRI) (solveFn : IRI → Option CoupledClassCert)
    (keepModels : Bool) (a : IRI) (satModels : Array (State × Array Bool)) :
    (coupledSolveAndVerifyWave core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig solveFn keepModels a satModels).1 =
      coupledSolveAndVerify core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig solveFn a satModels := by
  unfold coupledSolveAndVerifyWave coupledSolveAndVerify
  cases solveFn a with
  | none => rfl
  | some cert =>
    by_cases hv : verifyClassCert core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig a cert satModels = true <;>
      simp [hv]

private theorem coupledSolveAndVerifyWithFallbackWave_fst (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (sig : Std.HashSet IRI) (solveSat solveBase : IRI → Option CoupledClassCert) (a : IRI)
    (satModels : Array (State × Array Bool)) :
    (coupledSolveAndVerifyWithFallbackWave core ix res stBase critBase ctxBase sharedModels satSharedModels stSat critSat ctxSat sig solveSat solveBase a satModels).1 =
      coupledSolveAndVerifyWithFallback core ix res stBase critBase ctxBase sharedModels satSharedModels stSat critSat ctxSat sig solveSat solveBase a satModels := by
  unfold coupledSolveAndVerifyWithFallbackWave coupledSolveAndVerifyWithFallback
  rw [← coupledSolveAndVerifyWave_fst core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig solveSat true a satModels]
  rw [← coupledSolveAndVerifyWave_fst core ix res stBase critBase sharedModels #[] stBase critBase ctxBase sig solveBase false a satModels]
  cases coupledSolveAndVerifyWave core ix res stBase critBase sharedModels satSharedModels stSat critSat ctxSat sig solveSat true a satModels with
  | mk o pay =>
    cases o <;> rfl

private theorem coupledCertifyABoxGraft_eq (core : CoreTBox p) (ix : CoreTBox.Index) (res : Result)
    (g : LocalGraph) (baseCtx? : Option LocalCertCtx) :
    coupledCertifyABoxGraft core ix res g baseCtx? =
      let (st1, crit1) := graftStateWithNodeOf res.state res.critical g
      let ctx1 := buildLocalCertCtx core ix st1 crit1 baseCtx?
      if certLocalCertCtx core ix st1 crit1 ctx1 then some (st1, crit1, ctx1) else none := by
  unfold coupledCertifyABoxGraft
  have h1 : Observability.timed "coupled.graft.state"
      (fun _ => graftStateWithNodeOf res.state res.critical g) =
      graftStateWithNodeOf res.state res.critical g := Observability.timed_eq ..
  rw [h1]
  have h2 : Observability.timed "coupled.graft.build_ctx"
      (fun _ => buildLocalCertCtx core ix (graftStateWithNodeOf res.state res.critical g).1
        (graftStateWithNodeOf res.state res.critical g).2 baseCtx?) =
      buildLocalCertCtx core ix (graftStateWithNodeOf res.state res.critical g).1
        (graftStateWithNodeOf res.state res.critical g).2 baseCtx? := Observability.timed_eq ..
  dsimp only
  rw [h2]
  have h3 : Observability.timed "coupled.graft.cert_ctx"
      (fun _ => certLocalCertCtx core ix (graftStateWithNodeOf res.state res.critical g).1
        (graftStateWithNodeOf res.state res.critical g).2
        (buildLocalCertCtx core ix (graftStateWithNodeOf res.state res.critical g).1
          (graftStateWithNodeOf res.state res.critical g).2 baseCtx?)) =
      certLocalCertCtx core ix (graftStateWithNodeOf res.state res.critical g).1
        (graftStateWithNodeOf res.state res.critical g).2
        (buildLocalCertCtx core ix (graftStateWithNodeOf res.state res.critical g).1
          (graftStateWithNodeOf res.state res.critical g).2 baseCtx?) := Observability.timed_eq ..
  rw [h3]

private theorem par2IfSeq_eq {α γ : Type} (seqFirst : Bool) (f : Unit → Bool) (g : Unit → α)
    (onTrue : α → γ) (onFalse : Unit → γ) :
    par2IfSeq seqFirst f g onTrue onFalse =
      (let p := par2 f g; if p.1 then onTrue p.2 else onFalse ()) := by
  unfold par2IfSeq
  rw [par2_eq]
  cases seqFirst <;> rfl

private theorem overlapCheck_eq {γ : Type} (large : Bool) (check : Unit → Bool) (rest : Unit → Option γ) :
    overlapCheck large check rest = if !check () then none else rest () := by
  unfold overlapCheck
  cases large <;> cases h : check () <;> simp [par2_eq, h]

/-! #### Datatypes outside OWL 2 read in several ways -/

section Readings

variable {SatP : Prop} {UnsatP : IRI → Prop} {SubP : IRI → IRI → Prop} {named : List IRI}

/-- Whatever `h` says holds. -/
private def OnlyWhatHolds (UnsatP : IRI → Prop) (SubP : IRI → IRI → Prop) (named : List IRI) (h : ClassHierarchy) : Prop :=
  (∀ c ∈ h.unsatisfiable, c ∈ named ∧ UnsatP c) ∧
    ∀ a b, (a, b) ∈ h.subsumptions → a ∈ named ∧ b ∈ named ∧ SubP a b

/-- There is a model, and `h` says whatever holds. -/
private def AllThatHolds (SatP : Prop) (UnsatP : IRI → Prop) (SubP : IRI → IRI → Prop) (named : List IRI)
    (h : ClassHierarchy) : Prop :=
  SatP ∧ (∀ c ∈ h.unsatisfiable, c ∈ named) ∧ (∀ a b, (a, b) ∈ h.subsumptions → a ∈ named ∧ b ∈ named) ∧
    (∀ c ∈ named, UnsatP c → c ∈ h.unsatisfiable) ∧
    ∀ a ∈ named, ∀ b ∈ named, SubP a b → (a, b) ∈ h.subsumptions

/-- `h` is the answer. -/
private def Exact (SatP : Prop) (UnsatP : IRI → Prop) (SubP : IRI → IRI → Prop) (named : List IRI)
    (h : ClassHierarchy) : Prop :=
  SatP ∧ (∀ c, c ∈ h.unsatisfiable ↔ c ∈ named ∧ UnsatP c) ∧
    ∀ a b, (a, b) ∈ h.subsumptions ↔ a ∈ named ∧ b ∈ named ∧ SubP a b

private def KnownHolds (UnsatP : IRI → Prop) (SubP : IRI → IRI → Prop) (known : SatSeedResult) : Prop :=
  (∀ a ∈ known.clashed, UnsatP a) ∧ ∀ a, ∀ b ∈ known.knownSups.getD a #[], SubP a b

private theorem combineCustomData_spec {hWeak? hStrong? : Option ClassHierarchy} {s : SatSeedResult}
    (hw : ∀ h, hWeak? = some h → (h.consistent = false → ¬ SatP) ∧
      (h.consistent = true → OnlyWhatHolds UnsatP SubP named h))
    (hg : ∀ h, hStrong? = some h → h.consistent = true → AllThatHolds SatP UnsatP SubP named h)
    (hs : combineCustomData hWeak? hStrong? = some s) :
    ∃ h, s = { pureHierarchy? := some h } ∧ (h.consistent = false → ¬ SatP) ∧
      (h.consistent = true → Exact SatP UnsatP SubP named h) := by
  unfold combineCustomData at hs
  split at hs
  · cases hs
  · rename_i weak
    obtain ⟨hinc, hcon⟩ := hw weak rfl
    split at hs
    · rename_i hc
      injection hs with hs
      exact ⟨weak, hs.symm, hinc, fun h => by simp [h] at hc⟩
    · split at hs
      · rename_i strong
        split at hs
        · rename_i hm
          simp only [Bool.and_eq_true, beq_iff_eq] at hm
          obtain ⟨⟨hsc, hu⟩, hsub⟩ := hm
          injection hs with hs
          refine ⟨weak, hs.symm, hinc, fun hc => ?_⟩
          obtain ⟨hwu, hws⟩ := hcon hc
          obtain ⟨hsat, -, -, hsu, hss⟩ := hg strong rfl hsc
          exact ⟨hsat, fun c => ⟨hwu c, fun h => hu ▸ hsu c h.1 h.2⟩,
            fun a b => ⟨hws a b, fun h => hsub ▸ hss a h.1 b h.2.1 h.2.2⟩⟩
        · cases hs
      · cases hs

private theorem poolReadings_spec {weak : ClassHierarchy} {known : SatSeedResult} {strongs : List ClassHierarchy}
    {r : ClassHierarchy} (hbot : ∀ a ∈ named, ∀ b ∈ named, UnsatP a → SubP a b)
    (hw : OnlyWhatHolds UnsatP SubP named weak) (hk : KnownHolds UnsatP SubP known)
    (hg : ∀ h ∈ strongs, AllThatHolds SatP UnsatP SubP named h)
    (hr : poolReadings named weak known strongs = some r) :
    r.consistent = true ∧ Exact SatP UnsatP SubP named r := by
  unfold poolReadings at hr
  split at hr
  · cases hr
  · rename_i strong others
    dsimp only at hr
    split at hr
    · rename_i hok
      injection hr with hr
      subst hr
      obtain ⟨hsat, hun, hsn, hsu, hss⟩ := hg strong List.mem_cons_self
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_append, Array.mem_toList_iff,
        Bool.or_eq_true, Array.contains_iff_mem, Prod.forall] at hok
      obtain ⟨hoku, hoks⟩ := hok
      have hunsat : ∀ c, (c ∈ weak.unsatisfiable ∨ c ∈ known.clashed) → UnsatP c := fun c h =>
        h.elim (fun h => (hw.1 c h).2) (hk.1 c)
      refine ⟨rfl, hsat, fun c => ?_, fun a b => ?_⟩
      · simp only [List.mem_filter, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, Std.HashSet.contains_ofList, List.contains_iff_mem]
        exact ⟨fun h => ⟨hun c h.1, hunsat c (hoku c h.1 h.2)⟩, fun h => ⟨hsu c h.1 h.2, fun o ho =>
          (hg o (List.mem_cons_of_mem _ ho)).2.2.2.1 c h.1 h.2⟩⟩
      · simp only [ClassHierarchy.subsumptions, List.mem_filter, List.all_eq_true, List.mem_map, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂, Std.HashSet.contains_ofList, List.contains_iff_mem]
        constructor
        · rintro ⟨h, ho⟩
          obtain ⟨ha, hb⟩ := hsn a b h
          refine ⟨ha, hb, ?_⟩
          rcases hoks a b h ho with (h | h) | h
          · exact hbot a ha b hb (hunsat a h)
          · exact (hw.2 a b h).2.2
          · exact hk.2 a b h
        · rintro ⟨ha, hb, h⟩
          exact ⟨hss a ha b hb h, fun o ho => (hg o (List.mem_cons_of_mem _ ho)).2.2.2.2 a ha b hb h⟩
    · cases hr

private theorem addReading_spec {strongs : List ClassHierarchy} {h? : Option ClassHierarchy}
    (hg : ∀ h ∈ strongs, AllThatHolds SatP UnsatP SubP named h)
    (hh : ∀ h, h? = some h → h.consistent = true → AllThatHolds SatP UnsatP SubP named h) :
    ∀ h ∈ addReading strongs h?, AllThatHolds SatP UnsatP SubP named h := by
  unfold addReading
  split
  · split
    · rename_i h hc
      exact List.forall_mem_cons.mpr ⟨hh h rfl hc, hg⟩
    · exact hg
  · exact hg

private theorem settleReadings_spec {weak : ClassHierarchy} {known : SatSeedResult} {r : ClassHierarchy}
    (hbot : ∀ a ∈ named, ∀ b ∈ named, UnsatP a → SubP a b)
    (hw : OnlyWhatHolds UnsatP SubP named weak) (hk : KnownHolds UnsatP SubP known) :
    ∀ (hs : List (Unit → Option ClassHierarchy)) (strongs : List ClassHierarchy),
      (∀ k ∈ hs, ∀ h, k () = some h → h.consistent = true → AllThatHolds SatP UnsatP SubP named h) →
      (∀ h ∈ strongs, AllThatHolds SatP UnsatP SubP named h) →
      settleReadings named weak known hs strongs = some r →
      r.consistent = true ∧ Exact SatP UnsatP SubP named r
  | [], _, _, hg, hr => poolReadings_spec hbot hw hk hg hr
  | k :: hs, strongs, hhs, hg, hr => by
    unfold settleReadings at hr
    split at hr
    · rename_i hp
      injection hr with hr
      exact hr ▸ poolReadings_spec hbot hw hk hg hp
    · exact settleReadings_spec hbot hw hk hs _ (fun k' h' => hhs k' (List.mem_cons_of_mem _ h'))
        (addReading_spec hg (hhs k List.mem_cons_self)) hr

private theorem par2CustomData_spec {seqFirst : Bool} {f g : Unit → Option ClassHierarchy}
    {hs : List (Unit → Option ClassHierarchy)} {known : Unit → Option SatSeedResult} {s : SatSeedResult}
    (hbot : ∀ a ∈ named, ∀ b ∈ named, UnsatP a → SubP a b)
    (hf : ∀ h, f () = some h → (h.consistent = false → ¬ SatP) ∧
      (h.consistent = true → OnlyWhatHolds UnsatP SubP named h))
    (hg : ∀ k ∈ g :: hs, ∀ h, k () = some h → h.consistent = true → AllThatHolds SatP UnsatP SubP named h)
    (hk : ∀ k, known () = some k → KnownHolds UnsatP SubP k)
    (hr : par2CustomData seqFirst named f g hs known = some s) :
    ∃ h, s = { pureHierarchy? := some h } ∧ (h.consistent = false → ¬ SatP) ∧
      (h.consistent = true → Exact SatP UnsatP SubP named h) := by
  have hk' : KnownHolds UnsatP SubP ((known ()).getD {}) := by
    cases h : known () with
    | none => exact ⟨fun a ha => by simp at ha, fun a b hb => by simp at hb⟩
    | some k => exact hk k h
  have key : (match combineCustomData (f ()) (g ()) with
      | some r => some r
      | none => (f ()).bind fun weak =>
        (settleReadings named weak ((known ()).getD {}) hs (addReading [] (g ()))).map fun h =>
          ({ pureHierarchy? := some h } : SatSeedResult)) = some s →
      ∃ h, s = { pureHierarchy? := some h } ∧ (h.consistent = false → ¬ SatP) ∧
        (h.consistent = true → Exact SatP UnsatP SubP named h) := by
    intro hr
    split at hr
    · rename_i hc
      injection hr with hr
      exact hr ▸ combineCustomData_spec hf (hg g List.mem_cons_self) hc
    · rename_i hc
      obtain ⟨weak, hweak, hmap⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨r, hsettle, rfl⟩ := Option.map_eq_some_iff.mp hmap
      have hcon : weak.consistent = true := by
        cases h : weak.consistent with
        | true => rfl
        | false => simp [combineCustomData, hweak, h] at hc
      obtain ⟨hrc, hex⟩ := settleReadings_spec hbot ((hf weak hweak).2 hcon) hk' hs _
        (fun k h => hg k (List.mem_cons_of_mem _ h))
        (addReading_spec (strongs := []) (fun _ h => nomatch h) (hg g List.mem_cons_self)) hsettle
      exact ⟨r, rfl, fun h => by simp [hrc] at h, fun _ => hex⟩
  unfold par2CustomData at hr
  dsimp only at hr
  split at hr
  · split at hr
    · cases hr
    · rename_i weak hweak
      split at hr
      · rename_i hc
        injection hr with hr
        exact ⟨weak, hr.symm, (hf weak hweak).1, fun h => by simp [h] at hc⟩
      · exact key (hweak ▸ hr)
  · rw [par2_eq] at hr
    exact key hr

end Readings

/-! ### 3. Worker-Count Invariance (`classifyCoupledOrSeed_workers_eq`, `classifyCoupled_workers_eq`) -/

private theorem coupledSharedRaw_workers_eq {p : Problem} (core : CoreTBox p) (ix : CoreTBox.Index)
    (res : Result) (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (numWorkers : Nat) (params : CoupledParams) {baseSctx? : Option CoupledSearchCtx}
    {skipShared : Bool} :
    coupledSharedRaw core ix res stBase critBase ctxBase numWorkers params baseSctx? skipShared =
      coupledSharedRaw core ix res stBase critBase ctxBase 1 params baseSctx? skipShared := by
  unfold coupledSharedRaw
  simp only [mapParallel_eq]

private theorem coupledFinalize_workers_eq {p : Problem} (core : CoreTBox p) (stBase : State)
    (critBase : Array Bool) (namedClasses : List IRI)
    (certsList : List (IRI × Option VerifiedClassOut)) (numWorkers : Nat) :
    coupledFinalize core stBase critBase namedClasses certsList numWorkers =
      coupledFinalize core stBase critBase namedClasses certsList 1 := by
  unfold coupledFinalize buildHierarchy
  simp only [mapParallel_eq]

private theorem coupledRetryAltBases_workers_eq {p : Problem} (core : CoreTBox p) (ix : CoreTBox.Index)
    (res : Result) (critBase : Array Bool) (ctxBase : LocalCertCtx) (sctxUnsat : CoupledSearchCtx)
    (params : CoupledParams) (sig : Std.HashSet IRI) (failPrems : IRI → Array Nat)
    (hyp? : Option Hypertableau.HypFallback) (numWorkers : Nat) (turns : List Nat) :
    ∀ (fuel : Nat) (tried : List IRI) (certsList : List (IRI × Option VerifiedClassOut)),
      coupledRetryAltBases core ix res critBase ctxBase sctxUnsat params sig failPrems hyp? numWorkers turns tried
          fuel certsList =
        coupledRetryAltBases core ix res critBase ctxBase sctxUnsat params sig failPrems hyp? 1 turns tried
          fuel certsList
  | 0, _, _ => by simp only [coupledRetryAltBases]
  | fuel + 1, tried, certsList => by
    simp only [coupledRetryAltBases, mapParallel_eq,
      coupledRetryAltBases_workers_eq core ix res critBase ctxBase sctxUnsat params sig failPrems hyp? numWorkers
        turns fuel]

private theorem coupledTakeBaseTurns_workers_eq {p : Problem} (core : CoreTBox p) (ix : CoreTBox.Index)
    (res : Result) (critBase : Array Bool) (ctxBase : LocalCertCtx) (sctxUnsat : CoupledSearchCtx)
    (numWorkers : Nat) (params : CoupledParams) (sig : Std.HashSet IRI) (failPrems : IRI → Array Nat)
    (hyp? : Option Hypertableau.HypFallback) (solve : List Nat → IRI → Option VerifiedClassOut)
    (certsList : List (IRI × Option VerifiedClassOut)) :
    coupledTakeBaseTurns core ix res critBase ctxBase sctxUnsat numWorkers params sig failPrems hyp? solve
        certsList =
      coupledTakeBaseTurns core ix res critBase ctxBase sctxUnsat 1 params sig failPrems hyp? solve
        certsList := by
  unfold coupledTakeBaseTurns prepareFailPrems
  simp only [mapParallel_eq, coupledRetryAltBases_workers_eq (numWorkers := numWorkers)]

private theorem coupledSolveWithBase_workers_eq {p : Problem} (core : CoreTBox p) (ix : CoreTBox.Index)
    (res : Result) (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (numWorkers : Nat) (params : CoupledParams) (namedClasses : List IRI) (sig : Std.HashSet IRI)
    (sharedWithCtx : CoupledSearchCtx × List (Option LocalGraph))
    (ctxOrig? : Option LocalCertCtx) (sctxUnsat : CoupledSearchCtx)
    (satModels : Array (State × Array Bool)) :
    coupledSolveWithBase core ix res stBase critBase ctxBase numWorkers params namedClasses sig
        sharedWithCtx ctxOrig? sctxUnsat satModels =
      coupledSolveWithBase core ix res stBase critBase ctxBase 1 params namedClasses sig
        sharedWithCtx ctxOrig? sctxUnsat satModels := by
  unfold coupledSolveWithBase
  simp only [finishClasses_eq, mapParallel_eq, par2_eq, runCKPWaves_workers_eq, coupledFinalize_workers_eq,
    coupledTakeBaseTurns_workers_eq (numWorkers := numWorkers)]

private theorem coupledCritABoxSeeds_workers_eq {p : Problem} (maxWork? : Option Nat) (core : CoreTBox p)
    (ix : CoreTBox.Index) (res : Result) (numWorkers : Nat) (params : CoupledParams) (ctx0 : LocalCertCtx)
    (sctx0 : CoupledSearchCtx) :
    coupledCritABoxSeeds maxWork? core ix res numWorkers params ctx0 sctx0 =
      coupledCritABoxSeeds maxWork? core ix res 1 params ctx0 sctx0 := by
  unfold coupledCritABoxSeeds
  simp only [mapParallel_eq]

private theorem coupledCritABoxBase_workers_eq {p : Problem} (core : CoreTBox p) (ix : CoreTBox.Index)
    (res : Result) (numWorkers : Nat) (params : CoupledParams) (ctx0 : LocalCertCtx) (sctx0 : CoupledSearchCtx) :
    coupledCritABoxBase core ix res numWorkers params ctx0 sctx0 =
      coupledCritABoxBase core ix res 1 params ctx0 sctx0 := by
  unfold coupledCritABoxBase
  simp only [coupledCritABoxSeeds_workers_eq (numWorkers := numWorkers)]

private theorem buildHierarchy_workers_eq (namedClasses : List IRI) (isUnsat : IRI → Bool)
    (subsOf : IRI → Array IRI) (numWorkers : Nat) :
    buildHierarchy namedClasses isUnsat subsOf numWorkers =
      buildHierarchy namedClasses isUnsat subsOf 1 := by
  unfold buildHierarchy
  simp only [mapParallel_eq]

private theorem coupledResolveCritABox_workers_eq {p : Problem} (core : CoreTBox p) (ix : CoreTBox.Index)
    (res : Result) (abox : ABoxSeeds) (numWorkers : Nat) (params : CoupledParams)
    (namedClasses : List IRI) (sig : Std.HashSet IRI) (ctx0? : Option LocalCertCtx) :
    coupledResolveCritABox core ix res abox numWorkers params namedClasses sig ctx0? =
      coupledResolveCritABox core ix res abox 1 params namedClasses sig ctx0? := by
  unfold coupledResolveCritABox
  simp only [Observability.timed]
  rw [coupledCritABoxBase_workers_eq (numWorkers := numWorkers)]
  split
  · rfl
  · split
    · rw [coupledSharedRaw_workers_eq (numWorkers := numWorkers),
          coupledSolveWithBase_workers_eq (numWorkers := numWorkers)]
    · rfl

private theorem classifyCoupledProblem_workers_eq (p : Problem) (namedClasses : List IRI)
    (numWorkers : Nat) (params : CoupledParams) :
    classifyCoupledProblem p namedClasses numWorkers params =
      classifyCoupledProblem p namedClasses 1 params := by
  unfold classifyCoupledProblem
  simp -zeta only [Observability.timed_eq, Observability.emit_eq, Observability.leaveAllocated_eq, par2IfSeq_eq,
    buildHierarchy_workers_eq (numWorkers := numWorkers),
    coupledResolveCritABox_workers_eq (numWorkers := numWorkers),
    coupledSharedRaw_workers_eq (numWorkers := numWorkers),
    coupledSolveWithBase_workers_eq (numWorkers := numWorkers)]

/-- `classifyCoupledModule` produces the exact same result regardless of `numWorkers`. -/
theorem classifyCoupledModule_workers_eq (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat)
    (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) :
    classifyCoupledModule o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption =
      classifyCoupledModule o namedClasses 1 params useBinaryAbsorption useNominalAbsorption := by
  unfold classifyCoupledModule
  simp only [Observability.timed_eq, classifyCoupledProblem_workers_eq]

/-- `classifyCoupledOrSeed` produces the exact same result regardless of `numWorkers`. -/
theorem classifyCoupledOrSeed_workers_eq (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat)
    (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) :
    classifyCoupledOrSeed o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption =
      classifyCoupledOrSeed o namedClasses 1 params useBinaryAbsorption useNominalAbsorption :=
  classifyCoupledModule_workers_eq _ namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption

/-- `classifyCoupled` produces the exact same result regardless of `numWorkers`. -/
theorem classifyCoupled_workers_eq (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat)
    (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) :
    classifyCoupled o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption =
      classifyCoupled o namedClasses 1 params useBinaryAbsorption useNominalAbsorption := by
  unfold classifyCoupled
  rw [classifyCoupledOrSeed_workers_eq o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption]

/-! ### 4. End-to-End Soundness & Completeness (`classifyCoupled_sound_complete`) -/

private theorem coupled_normalizeWithDefs_entails_subClass_iff {o : Ontology} {defs : DatatypeDefs}
    {p : Problem} (hnorm : normalizeWithDefs o = some (defs, p))
    {a b : IRI} (ha : isCoreClassIRI a = true) (hb : isCoreClassIRI b = true) :
    Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
      ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x := by
  obtain ⟨haT, haN⟩ := coreClassIRI_beq_false ha
  obtain ⟨hbT, hbN⟩ := coreClassIRI_beq_false hb
  have hq : queryToInclusions defs (.subClassOf (.named a) (.named b)) =
      some [⟨.lit a true, .lit b true⟩] := by
    simp [queryToInclusions, unfoldAxiom, unfoldClassExpr, rawQueryToInclusions,
      normClassExpr, haT, haN, hbT, hbN]
  have hnoAnon : ∀ q ∈ ([⟨.lit a true, .lit b true⟩] : List Inclusion),
      q.sub.hasNoAnon = true ∧ q.sup.hasNoAnon = true := by
    intro q hqm; rw [List.mem_singleton.mp hqm]; exact ⟨rfl, rfl⟩
  have hEnt := (query_entails_iff_inclusions hnorm hq hnoAnon).1
  rw [hEnt]
  simp only [List.mem_singleton, forall_eq, Concept.toClassExpr]
  constructor
  · intro h i hm x hx
    obtain ⟨_, hsat⟩ := h i (satisfies_models ((satisfies_toOntology_iff i p).mpr hm))
    exact hsat _ (List.mem_singleton_self _) x hx
  · intro h i ⟨assign, hsat⟩
    refine ⟨assign, fun ax hax => ?_⟩
    rw [List.mem_singleton.mp hax]
    exact h (i.withAnonymous assign) ((satisfies_toOntology_iff _ p).mp hsat)

private theorem coupled_normalizeWithDefs_entails_unsat_iff {o : Ontology} {defs : DatatypeDefs}
    {p : Problem} (hnorm : normalizeWithDefs o = some (defs, p))
    {a : IRI} (ha : isCoreClassIRI a = true) :
    Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] ↔
      ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x := by
  obtain ⟨haT, haN⟩ := coreClassIRI_beq_false ha
  have hnT : (nothing == thing) = false := by decide
  have hq : queryToInclusions defs (.subClassOf (.named a) (.named nothing)) =
      some [⟨.lit a true, .bottom⟩] := by
    simp [queryToInclusions, unfoldAxiom, unfoldClassExpr, rawQueryToInclusions,
      normClassExpr, haT, haN, hnT]
  have hnoAnon : ∀ q ∈ ([⟨.lit a true, .bottom⟩] : List Inclusion),
      q.sub.hasNoAnon = true ∧ q.sup.hasNoAnon = true := by
    intro q hqm; rw [List.mem_singleton.mp hqm]; exact ⟨rfl, rfl⟩
  have hEnt := (query_entails_iff_inclusions hnorm hq hnoAnon).1
  rw [hEnt]
  simp only [List.mem_singleton, forall_eq, Concept.toClassExpr]
  constructor
  · intro h i hm x hx
    obtain ⟨_, hsat⟩ := h i (satisfies_models ((satisfies_toOntology_iff i p).mpr hm))
    have hbot := hsat _ (List.mem_singleton_self _) x hx
    exact i.nothingExt x hbot
  · intro h i ⟨assign, hsat⟩
    refine ⟨assign, fun ax hax => ?_⟩
    rw [List.mem_singleton.mp hax]
    intro x hx
    exact False.elim (h (i.withAnonymous assign) ((satisfies_toOntology_iff _ p).mp hsat) x hx)

private theorem mem_foldl_push_extra (xs : List (IRI × Nat × IntRefute)) (init : Array IRI) (b : IRI) :
    b ∈ (xs.foldl (fun acc e => acc.push e.1) init).toList ↔ b ∈ init.toList ∨ ∃ e ∈ xs, e.1 = b := by
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, Array.toList_push, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((h0 | heq) | ⟨e, he, rfl⟩)
      · exact .inl h0
      · exact .inr ⟨hd, .inl rfl, heq.symm⟩
      · exact .inr ⟨e, .inr he, rfl⟩
    · rintro (h0 | ⟨e, rfl | he, heq⟩)
      · exact .inl (.inl h0)
      · exact .inl (.inr heq.symm)
      · exact .inr ⟨e, he, heq⟩

private theorem mem_foldl_insert_extra (xs : List (IRI × Nat × IntRefute))
    (init : Std.HashSet IRI) (b : IRI) :
    b ∈ xs.foldl (fun acc e => acc.insert e.1) init ↔ b ∈ init ∨ ∃ e ∈ xs, e.1 = b := by
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((heq | h0) | ⟨e, he, rfl⟩)
      · exact .inr ⟨hd, .inl rfl, heq⟩
      · exact .inl h0
      · exact .inr ⟨e, .inr he, rfl⟩
    · rintro (h0 | ⟨e, rfl | he, heq⟩)
      · exact .inl (.inr h0)
      · exact .inl (.inl heq)
      · exact .inr ⟨e, he, heq⟩

private theorem certMap_lookup_of_allOk (namedClasses : List IRI)
    (f : IRI → Option VerifiedClassOut) (P : IRI → VerifiedClassOut → Prop)
    (hall : ∀ x ∈ namedClasses, ∃ out, f x = some out ∧ P x out) :
    let m := buildCertMap (namedClasses.map fun a => (a, f a))
    ∀ a ∈ namedClasses, ∃ out, m[a]? = some out ∧ P a out := by
  have hstep : ∀ (xs : List IRI) (init : Std.HashMap IRI VerifiedClassOut),
      (∀ a out, init[a]? = some out → P a out) →
      (∀ x ∈ xs, ∃ out, f x = some out ∧ P x out) →
      let m := (xs.map fun a => (a, f a)).foldl (init := init) fun m ac =>
        match ac.2 with | some out => m.insert ac.1 out | none => m
      (∀ a out, m[a]? = some out → P a out) ∧
      (∀ a, (a ∈ xs ∨ ∃ c0, init[a]? = some c0) → ∃ out, m[a]? = some out ∧ P a out) := by
    intro xs
    induction xs with
    | nil =>
      intro init hinit _
      refine ⟨hinit, fun a ha => ?_⟩
      rcases ha with hmem | ⟨c0, hget⟩
      · cases hmem
      · exact ⟨c0, hget, hinit a c0 hget⟩
    | cons x rest ih =>
      intro init hinit hxs
      obtain ⟨outX, hfx, hPx⟩ := hxs x (List.mem_cons_self ..)
      simp only [List.map_cons, List.foldl_cons, hfx]
      have hinit' : ∀ a out, (init.insert x outX)[a]? = some out → P a out := by
        intro a out hget
        rw [Std.HashMap.getElem?_insert] at hget
        by_cases heq : (x == a) = true
        · rw [heq, ite_eq_left rfl, Option.some.injEq] at hget
          have haEq := beq_iff_eq.mp heq
          subst haEq hget; exact hPx
        · rw [ite_eq_right heq] at hget; exact hinit a out hget
      obtain ⟨h1, h2⟩ := ih (init.insert x outX) hinit' (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      refine ⟨h1, fun a ha => ?_⟩
      apply h2 a
      rcases ha with hmem | ⟨c0, hget⟩
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact .inr ⟨outX, by rw [Std.HashMap.getElem?_insert]; simp⟩
        · exact .inl hrest
      · by_cases heq : (x == a) = true
        · exact .inr ⟨outX, by rw [Std.HashMap.getElem?_insert, ite_eq_left heq]⟩
        · exact .inr ⟨c0, by rw [Std.HashMap.getElem?_insert, ite_eq_right heq]; exact hget⟩
  dsimp only [buildCertMap]
  intro a ha
  exact (hstep namedClasses {} (fun _ _ h => by simp at h) hall).2 a (.inl ha)

private theorem coupledCheckIntRefute_ind_unsat {p : Problem} (c : CoreTBox p) (st : State)
    {iri : IRI} {jInd : Nat} {pf : IntRefute}
    (hsat : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound c st i)
    (hlk : c.table.lookup (.nom (.named iri) true) = some jInd)
    (hchk : checkIntRefuteRoot c c.index st #[jInd] pf = true) :
    ¬ ∃ i : Interpretation datatypeMap, p.Models i := by
  rintro ⟨i, hm⟩
  refine checkIntRefute_sound c i hm (hsat i hm) hchk (i.individuals (.named iri)) ?_
  intro k hk
  have hk' : k = jInd := by simpa using hk
  subst hk'
  rw [c.concept_eq_of_getElem? (Table.lookup_spec hlk)]
  rfl

private theorem coupledSubsumers_mem_of_label {p : Problem} (c : CoreTBox p) {res : Result}
    {stBase : State} {critBase : Array Bool}
    (hcl : SatClosed c stBase critBase) {signature : Std.HashSet IRI}
    {idx v j : Nat} {b : IRI}
    (hno : res.state.nodeOf[idx]? = some v) (hv : ActiveNode stBase critBase v)
    (hllEq : stBase.labelList.getD v #[] = res.state.labelList.getD v #[])
    (hj : j ∈ stBase.labels.getD v {}) (hcj : c.concept j = .lit b true)
    (hsig : b ∈ signature) :
    b ∈ (subsumers c res signature idx).toList := by
  unfold subsumers
  rw [hno]; dsimp only
  have hjLL : j ∈ (res.state.labelList.getD v #[]).toList := by
    rw [← hllEq]; exact (hcl.labelListIff v hv j).mpr hj
  have hjlt : j < c.table.concepts.size := hcl.labelInBounds v hv j hj
  have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
  have hnd : c.table.nodes.getD j .top = .lit b true := by
    have hok := c.wf.nodes j hjN
    have hgetN : c.table.nodes[j]? = some (c.table.nodes.getD j .top) := by
      simp [Array.getD_eq_getD_getElem?, hjN]
    have hgetC : c.table.concepts[j]? = some (c.concept j) := by
      simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
    unfold Table.NodeOK at hok
    rw [hgetN, hgetC, hcj] at hok
    cases hndJ : c.table.nodes.getD j .top with
    | lit a pos =>
      rw [hndJ] at hok; cases hok; rfl
    | atom a =>
      rw [hndJ] at hok
      have hav := hcl.atomValid v hv j hj a hndJ
      rw [← hok] at hav
      exact absurd hav id
    | top | bottom | conj _ _ | disj _ _ | some _ _ | all _ _ | min _ _ _ | max _ _ _ =>
      rw [hndJ] at hok; simp_all
  have hstep : ∀ (l : List Nat) (out : Array IRI),
      (b ∈ out.toList ∨ j ∈ l) →
      b ∈ (ForIn.forIn (m := Id) l out fun k __s =>
        match c.table.nodes.getD k .top with
        | .lit a true =>
          if signature.contains a = true then pure (ForInStep.yield (__s.push a))
          else pure (ForInStep.yield __s)
        | _ => pure (ForInStep.yield __s)).run.toList := by
    intro l
    induction l with
    | nil =>
      intro out hor
      rcases hor with h0 | h1
      · exact h0
      · simp at h1
    | cons k rest ih =>
      intro out hor
      have hbody : (ForIn.forIn (m := Id) (k :: rest) out fun k __s =>
          match c.table.nodes.getD k .top with
          | .lit a true =>
            if signature.contains a = true then pure (ForInStep.yield (__s.push a))
            else pure (ForInStep.yield __s)
          | _ => pure (ForInStep.yield __s)).run =
          (ForIn.forIn (m := Id) rest
            (match c.table.nodes.getD k .top with
             | .lit a true => if signature.contains a = true then out.push a else out
             | _ => out) fun k __s =>
          match c.table.nodes.getD k .top with
          | .lit a true =>
            if signature.contains a = true then pure (ForInStep.yield (__s.push a))
            else pure (ForInStep.yield __s)
          | _ => pure (ForInStep.yield __s)).run := by
        simp only [List.forIn_cons]
        cases hnk : c.table.nodes.getD k .top with
        | lit a pos =>
          cases pos with
          | false => rfl
          | true => by_cases hc : signature.contains a = true <;> simp [hc]
        | _ => rfl
      rw [hbody]
      apply ih
      rcases hor with h0 | hmem
      · left
        cases hnk : c.table.nodes.getD k .top with
        | lit a pos =>
          cases pos with
          | false => exact h0
          | true =>
            by_cases hc : signature.contains a = true
            · simp [hc, Array.toList_push, h0]
            · simp [hc, h0]
        | _ => exact h0
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · left
          rw [hnd]
          have hc : signature.contains b = true := Std.HashSet.contains_iff_mem.mpr hsig
          simp [hc, Array.toList_push]
        · exact .inr hrest
  rw [← Array.forIn_toList]
  exact hstep (res.state.labelList.getD v #[]).toList #[] (.inr hjLL)

private theorem verifyClassCert_spec {p : Problem} (core : CoreTBox p)
    (namedClasses : List IRI) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (satModels : Array (State × Array Bool))
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index stBase critBase ctxBase = true)
    (hllLt : ∀ v < res.state.rep.size,
      stBase.labelList.getD v #[] = res.state.labelList.getD v #[])
    (hsharedOk : ∀ g ∈ sharedModels.toList,
      checkLocalModel core core.index stBase critBase ctxBase g false = true)
    (hsatSharedOk : ∀ g ∈ satSharedModels.toList,
      checkLocalModel core core.index stSat critSat ctxSat g false = true)
    (hctxSat : certLocalCertCtx core core.index stSat critSat ctxSat = true)
    (hsatModsOk : ∀ m ∈ satModels.toList, certifySatClosedStrict core m.1 m.2 = true)
    {a : IRI} (_haMem : a ∈ namedClasses) {cert : CoupledClassCert}
    (hvc : verifyClassCert core core.index res
      stBase critBase sharedModels satSharedModels stSat critSat ctxSat (buildSignatureSet namedClasses) a cert satModels = true) :
    (cert.isUnsat = true ↔
      ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
    (cert.isUnsat = false →
      (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
      (∀ b, b ∈ cert.allSubs.toList ↔
        b ∈ namedClasses ∧
        ∀ i : Interpretation datatypeMap, p.Models i →
          ∀ x, i.classes a x → i.classes b x)) := by
  let sig := buildSignatureSet namedClasses
  have hcoreP : CoreProblem core := certifyCoreProblem_sound core hcertCore
  have hclBase : SatClosed core stBase critBase := certLocalCertCtx_satClosed core hcoreP hctx
  have hlabelListOfCheck : ∀ {st' : State} {crit' : Array Bool} {ctx' : LocalCertCtx} {g : LocalGraph} {u : Nat}
      {ap : Bool},
      certLocalCertCtx core core.index st' crit' ctx' = true →
      checkLocalModel core core.index st' crit' ctx' g ap = true →
      u < g.rep.size →
      ∀ j, j ∈ g.labels.getD u {} → j ∈ (g.labelList.getD u #[]).toList := by
    intro st' crit' ctx' g u ap hctx' hg' hu j hj
    have hcl' := checkLocalModel_satClosed core hcoreP hctx' hg'
    have hstCl' := certLocalCertCtx_satClosed core hcoreP hctx'
    have hglabS : g.labels.size = g.rep.size := by
      have h1 := hcl'.labelsSize; have h2 := hstCl'.labelsSize
      simp only [graftState, Array.size_append] at h1; omega
    have hgllS : g.labelList.size = g.rep.size := by
      have h1 := hcl'.labelListSize; have h2 := hstCl'.labelListSize
      simp only [graftState, Array.size_append] at h1; omega
    have hbaseSz : (Array.ofFn fun i : Fin crit'.size =>
        if isDeactivated g i.val then true else crit'[i]).size = st'.rep.size := by
      simp [hstCl'.critSize]
    have hvAct : ActiveNode (graftState st' g) (graftCrit crit' g) (st'.rep.size + u) := by
      unfold ActiveNode graftState graftCrit
      refine ⟨by simp; omega, ?_, ?_⟩
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
            (by simp [hstCl'.critSize, Array.size_replicate]; omega)]
        rw [Array.getElem_append_right (by rw [hbaseSz]; omega)]
        simp
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
            (by simp [hstCl'.clashedSize, Array.size_replicate]; omega)]
        rw [Array.getElem_append_right (by rw [hstCl'.clashedSize]; omega)]
        simp [hstCl'.clashedSize]
    have hlabEq : (graftState st' g).labels.getD (st'.rep.size + u) {} = g.labels.getD u {} := by
      simp only [graftState]
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by simp [hstCl'.labelsSize, hglabS]; omega),
          Array.getElem?_eq_getElem (by omega)]
      rw [Array.getElem_append_right (by rw [hstCl'.labelsSize]; omega)]
      simp [hstCl'.labelsSize]
    have hllEq : (graftState st' g).labelList.getD (st'.rep.size + u) #[] = g.labelList.getD u #[] := by
      simp only [graftState]
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by simp [hstCl'.labelListSize, hgllS]; omega),
          Array.getElem?_eq_getElem (by omega)]
      rw [Array.getElem_append_right (by rw [hstCl'.labelListSize]; omega)]
      simp [hstCl'.labelListSize]
    have hiff := hcl'.labelListIff (st'.rep.size + u) hvAct j
    rw [hllEq, hlabEq] at hiff
    exact hiff.mpr hj
  cases cert with
  | clashedSat =>
    unfold verifyClassCert at hvc
    cases hcs : classStatusAt core res a with
    | none => rw [hcs] at hvc; cases hvc
    | some tup =>
      rcases tup with ⟨idx, v, cl, cr⟩
      rw [hcs] at hvc
      unfold classStatusAt at hcs
      cases hlk : core.table.lookup (.lit a true) with
      | none => simp [hlk] at hcs
      | some idx' =>
        simp only [hlk] at hcs
        cases hno : res.state.nodeOf[idx']? with
        | none => simp [hno] at hcs
        | some v' =>
          simp only [hno] at hcs
          split at hcs
          · rename_i hvlt
            simp only [Option.some.injEq, Prod.mk.injEq] at hcs
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs
            exact ⟨⟨fun _ i hm x hx => satFacts_clashed_unsat core i res.state (hfacts i hm) hlk hno hvlt hvc x hx,
              fun _ => rfl⟩, fun h => by cases h⟩
          · cases hcs
  | nonCritSat idx subs =>
    unfold verifyClassCert at hvc
    cases hcs : coupledClassStatusAtBase core core.index res stBase critBase a with
    | none => rw [hcs] at hvc; cases hvc
    | some tup =>
      rcases tup with ⟨idx', v, cl, cr⟩
      rw [hcs] at hvc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hvc
      obtain ⟨⟨⟨rfl, hclF⟩, hcrF⟩, rfl⟩ := hvc
      unfold coupledClassStatusAtBase at hcs
      cases hlk : core.table.lookup (.lit a true) with
      | none => simp [hlk] at hcs
      | some idx0 =>
        simp only [hlk] at hcs
        cases hno : res.state.nodeOf[idx0]? with
        | none => simp [hno] at hcs
        | some v0 =>
          simp only [hno] at hcs
          split at hcs
          · rename_i hvlt
            simp only [Option.some.injEq, Prod.mk.injEq] at hcs
            obtain ⟨rfl, rfl, rfl, hcrDef⟩ := hcs
            rw [← hcrDef] at hcrF
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
              decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hcrF
            obtain ⟨_, ⟨⟨⟨⟨hvBaseLt, hcrBaseF⟩, hclBaseF⟩, hrepBaseEq⟩, hrootBase⟩⟩ := hcrF
            have hact : ActiveNode stBase critBase v0 := ⟨hvBaseLt, hcrBaseF, hclBaseF⟩
            obtain ⟨hmU, hholdsU, hcompU⟩ := unravel_root_sat_and_complete core hclBase hcoreP hact
              (certLocalCertCtx_rootSomeOk core hcoreP hctx _ hact hrootBase)
            rw [hrepBaseEq, core.concept_eq_of_getElem? (Table.lookup_spec hlk)] at hholdsU hcompU
            have hsatA : ∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x :=
              ⟨_, hmU, _, hholdsU⟩
            refine ⟨⟨(fun h => by cases h), (fun hunsat => by
              obtain ⟨i, hm, x, hx⟩ := hsatA; exact False.elim (hunsat i hm x hx))⟩,
              fun _ => ⟨hsatA, fun b => ?_⟩⟩
            constructor
            · intro hb
              have hsigB := subsumers_mem_signature core res sig idx0 hb
              exact ⟨(mem_coupledBuildSigSet namedClasses b).mp hsigB,
                fun i hm x hx => satFacts_subsumers_sound core i res sig (hfacts i hm) hlk hb x hx⟩
            · rintro ⟨hbMem, hent⟩
              obtain ⟨hbCore, _⟩ := hclsCore b hbMem
              have hsigB := (mem_coupledBuildSigSet namedClasses b).mpr hbMem
              obtain ⟨jB, hjB, hcjB⟩ := hcompU b hbCore hent
              exact coupledSubsumers_mem_of_label core hclBase hno hact (hllLt v0 hvlt) hjB hcjB hsigB
          · cases hcs
  | critUnsat idxA pf =>
    unfold verifyClassCert at hvc
    simp only [Bool.and_eq_true, beq_iff_eq] at hvc
    exact ⟨⟨fun _ => checkIntRefute_unsat core res.state hfacts hvc.1 hvc.2,
      fun _ => rfl⟩, fun h => by cases h⟩
  | critSat idxA satSubs baseRefs satModelRefs sharedRefs satSharedRefs models extraSubs =>
    unfold verifyClassCert at hvc
    dsimp only at hvc
    simp only [Bool.and_eq_true, beq_iff_eq] at hvc
    obtain ⟨⟨hlkA, rfl⟩, hmod⟩ := hvc
    have hgetMem : ∀ {α : Type} {arr : Array α} {k : Nat} {x : α},
        arr[k]? = some x → x ∈ arr.toList := by
      intro α arr k x hget
      have hlt : k < arr.size := by
        cases h : decide (k < arr.size) with
        | true => exact decide_eq_true_eq.mp h
        | false =>
          rw [Array.getElem?_eq_none (Nat.le_of_not_lt (decide_eq_false_iff_not.mp h))] at hget
          cases hget
      rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hget
      subst hget; exact Array.mem_def.mp (Array.getElem_mem hlt)
    have hbaseNodeSpec : ∀ {v : Nat},
        ActiveNode stBase critBase v → rootOkB core core.index stBase critBase v = true →
        idxA ∈ stBase.labels.getD v {} →
        (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
        (∀ b, isCoreClassIRI b = true →
          (∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) →
          ∃ idxB, core.table.lookup (.lit b true) = some idxB ∧ idxB ∈ stBase.labels.getD v {}) := by
      intro v hvAct hvRoot hvA
      have hrootV := certLocalCertCtx_rootSomeOk core hcoreP hctx v hvAct hvRoot
      have hmU := unravel_models core hclBase hcoreP hvAct hrootV
      let iU := unravelInterp core stBase critBase v hclBase hvAct
      let xU := rootObj core stBase critBase v hclBase hvAct
      have hA : iU.classes a xU :=
        (unravel_named_iff core hclBase hvAct (hclsCore a _haMem).1).mpr
          ⟨idxA, hvA, core.concept_eq_of_getElem? (Table.lookup_spec hlkA)⟩
      refine ⟨⟨iU, hmU, xU, hA⟩, fun b hbCore hent => ?_⟩
      obtain ⟨jB, hjB, hcjB⟩ := (unravel_named_iff core hclBase hvAct hbCore).mp (hent iU hmU xU hA)
      have hjlt : jB < core.table.concepts.size := hclBase.labelInBounds v hvAct jB hjB
      have hcj' : core.table.concepts[jB]'hjlt = .lit b true := by
        have : core.concept jB = core.table.concepts[jB]'hjlt := by
          simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
        exact this.symm.trans hcjB
      exact ⟨jB, by rw [← hcj']; exact hcoreP.canon.lookupComplete jB hjlt, hjB⟩
    have hsatModNodeSpec : ∀ {m : State × Array Bool} {v : Nat},
        m ∈ satModels.toList → ActiveNode m.1 m.2 v → idxA ∈ m.1.labels.getD v {} →
        (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
        (∀ b, isCoreClassIRI b = true →
          (∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) →
          ∃ idxB, core.table.lookup (.lit b true) = some idxB ∧ idxB ∈ m.1.labels.getD v {}) := by
      intro m v hmMem hvAct hvA
      have hcertM := hsatModsOk m hmMem
      have hclM := certifySatClosedStrict_sound core hcoreP hcertM
      have hrootV := certifySatClosedStrict_rootSomeOk core hcoreP hcertM v hvAct
      have hmU := unravel_models core hclM hcoreP hvAct hrootV
      let iU := unravelInterp core m.1 m.2 v hclM hvAct
      let xU := rootObj core m.1 m.2 v hclM hvAct
      have hA : iU.classes a xU :=
        (unravel_named_iff core hclM hvAct (hclsCore a _haMem).1).mpr
          ⟨idxA, hvA, core.concept_eq_of_getElem? (Table.lookup_spec hlkA)⟩
      refine ⟨⟨iU, hmU, xU, hA⟩, fun b hbCore hent => ?_⟩
      obtain ⟨jB, hjB, hcjB⟩ := (unravel_named_iff core hclM hvAct hbCore).mp (hent iU hmU xU hA)
      have hjlt : jB < core.table.concepts.size := hclM.labelInBounds v hvAct jB hjB
      have hcj' : core.table.concepts[jB]'hjlt = .lit b true := by
        have : core.concept jB = core.table.concepts[jB]'hjlt := by
          simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
        exact this.symm.trans hcjB
      exact ⟨jB, by rw [← hcj']; exact hcoreP.canon.lookupComplete jB hjlt, hjB⟩
    -- Extract the first witness label list `ll0` and verify both `hsatA` and `hidxInLL`
    have hfirst : ∃ (ll0 : Array Nat),
        firstWitnessLabels stBase sharedModels satSharedModels baseRefs sharedRefs satSharedRefs models satModels satModelRefs = some ll0 ∧
        (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
        (∀ b, isCoreClassIRI b = true →
          (∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) →
          ∃ idxB, core.table.lookup (.lit b true) = some idxB ∧ idxB ∈ ll0.toList) := by
      unfold firstWitnessLabels at hmod ⊢
      cases hb0 : baseRefs[0]? with
      | some v0 =>
        rw [hb0] at hmod; dsimp only at hmod
        simp only [Bool.and_eq_true] at hmod
        have hv0Ok := Coupled.array_all_sound hmod.1.1.1.1.1.1 v0 (hgetMem hb0)
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv0Ok
        have hvAct : ActiveNode stBase critBase v0 := ⟨hv0Ok.1.1.1.1, hv0Ok.1.1.1.2, hv0Ok.1.1.2⟩
        obtain ⟨hsatA, hcomp⟩ := hbaseNodeSpec hvAct hv0Ok.1.2 (Std.HashSet.contains_iff_mem.mp hv0Ok.2)
        refine ⟨stBase.labelList.getD v0 #[], rfl, hsatA, fun b hbCore hent => ?_⟩
        obtain ⟨idxB, hlkB, hmemB⟩ := hcomp b hbCore hent
        exact ⟨idxB, hlkB, (hclBase.labelListIff v0 hvAct idxB).mpr hmemB⟩
      | none =>
        rw [hb0] at hmod; dsimp only at hmod
        cases hsmref0 : satModelRefs[0]? with
        | some ref0 =>
          rw [hsmref0] at hmod; dsimp only at hmod
          cases hsm0 : satModels[ref0.1]? with
          | none => rw [hsm0] at hmod; cases hmod
          | some m0 =>
            rw [hsm0] at hmod; dsimp only at hmod
            simp only [Bool.and_eq_true] at hmod
            have href0Ok := Coupled.array_all_sound hmod.1.1.1.1.1.2 ref0 (hgetMem hsmref0)
            rw [hsm0] at href0Ok; dsimp only at href0Ok
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at href0Ok
            have hm0Mem : m0 ∈ satModels.toList := hgetMem hsm0
            have hvAct : ActiveNode m0.1 m0.2 ref0.2 := ⟨href0Ok.1.1.1, href0Ok.1.1.2, href0Ok.1.2⟩
            have hclM0 := certifySatClosedStrict_sound core hcoreP (hsatModsOk m0 hm0Mem)
            obtain ⟨hsatA, hcomp⟩ := hsatModNodeSpec hm0Mem hvAct (Std.HashSet.contains_iff_mem.mp href0Ok.2)
            refine ⟨m0.1.labelList.getD ref0.2 #[], by simp [hsm0], hsatA, fun b hbCore hent => ?_⟩
            obtain ⟨idxB, hlkB, hmemB⟩ := hcomp b hbCore hent
            exact ⟨idxB, hlkB, (hclM0.labelListIff ref0.2 hvAct idxB).mpr hmemB⟩
        | none =>
          rw [hsmref0] at hmod; dsimp only at hmod
          cases hsref0 : satSharedRefs[0]? with
          | some ref0 =>
            rw [hsref0] at hmod; dsimp only at hmod
            cases hssm0 : satSharedModels[ref0.1]? with
            | none => rw [hssm0] at hmod; cases hmod
            | some g0 =>
              rw [hssm0] at hmod; dsimp only at hmod
              simp only [Bool.and_eq_true] at hmod
              have href0Ok := Coupled.array_all_sound hmod.1.1.1.2 ref0 (hgetMem hsref0)
              rw [hssm0] at href0Ok; dsimp only at href0Ok
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at href0Ok
              have hg0Check := hsatSharedOk g0 (hgetMem hssm0)
              have hspec := checkLocalModel_sat_and_nonEntails_at core hcertCore hctxSat hg0Check ref0.2 href0Ok.1.1 (by simp [localRootOk, LocalGraph.mayLean, href0Ok.1.2])
              refine ⟨g0.labelList.getD ref0.2 #[], by simp [hssm0],
                hspec.2.1 a idxA hlkA (Std.HashSet.contains_iff_mem.mp href0Ok.2),
                fun b hbCore hent => ?_⟩
              obtain ⟨idxB, hlkB, hmemB⟩ : ∃ idxB, core.table.lookup (.lit b true) = some idxB ∧ idxB ∈ g0.labels.getD ref0.2 {} :=
                Classical.byContradiction fun hnone =>
                  hspec.2.2 a idxA hlkA (Std.HashSet.contains_iff_mem.mp href0Ok.2) b hbCore
                    (fun idxB hlkB hmem => hnone ⟨idxB, hlkB, hmem⟩) hent
              exact ⟨idxB, hlkB, hlabelListOfCheck hctxSat hg0Check href0Ok.1.1 idxB hmemB⟩
          | none =>
            rw [hsref0] at hmod; dsimp only at hmod
            cases href0 : sharedRefs[0]? with
            | some ref0 =>
              rw [href0] at hmod; dsimp only at hmod
              cases hsm0 : sharedModels[ref0.1]? with
              | none => rw [hsm0] at hmod; cases hmod
              | some g0 =>
                rw [hsm0] at hmod; dsimp only at hmod
                simp only [Bool.and_eq_true] at hmod
                have href0Ok := Coupled.array_all_sound hmod.1.1.1.1.2 ref0 (hgetMem href0)
                rw [hsm0] at href0Ok; dsimp only at href0Ok
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at href0Ok
                have hg0Check := hsharedOk g0 (hgetMem hsm0)
                have hspec := checkLocalModel_sat_and_nonEntails_at core hcertCore hctx hg0Check ref0.2 href0Ok.1.1 (by simp [localRootOk, LocalGraph.mayLean, href0Ok.1.2])
                refine ⟨g0.labelList.getD ref0.2 #[], by simp [hsm0],
                  hspec.2.1 a idxA hlkA (Std.HashSet.contains_iff_mem.mp href0Ok.2),
                  fun b hbCore hent => ?_⟩
                obtain ⟨idxB, hlkB, hmemB⟩ : ∃ idxB, core.table.lookup (.lit b true) = some idxB ∧ idxB ∈ g0.labels.getD ref0.2 {} :=
                  Classical.byContradiction fun hnone =>
                    hspec.2.2 a idxA hlkA (Std.HashSet.contains_iff_mem.mp href0Ok.2) b hbCore
                      (fun idxB hlkB hmem => hnone ⟨idxB, hlkB, hmem⟩) hent
                exact ⟨idxB, hlkB, hlabelListOfCheck hctx hg0Check href0Ok.1.1 idxB hmemB⟩
            | none =>
              rw [href0] at hmod; dsimp only at hmod
              cases hm0 : models[0]? with
              | none => rw [hm0] at hmod; cases hmod
              | some g0 =>
                rw [hm0] at hmod; dsimp only at hmod
                simp only [Bool.and_eq_true] at hmod
                have hm0Ok := Bool.and_eq_true_iff.mp (Coupled.array_all_sound hmod.1.1.2 g0 (hgetMem hm0))
                have h0lt : 0 < g0.rep.size := Nat.pos_of_ne_zero fun hz => by
                  have h1 := hm0Ok.2; unfold checkLocalModel at h1; simp [hz] at h1
                have hspec := checkLocalModel_sat_and_nonEntails core hcertCore hctxSat hm0Ok.2
                refine ⟨g0.labelList.getD 0 #[], rfl,
                  hspec.2.1 a idxA hlkA (Std.HashSet.contains_iff_mem.mp hm0Ok.1),
                  fun b hbCore hent => ?_⟩
                obtain ⟨idxB, hlkB, hmemB⟩ : ∃ idxB, core.table.lookup (.lit b true) = some idxB ∧ idxB ∈ g0.labels.getD 0 {} :=
                  Classical.byContradiction fun hnone =>
                    hspec.2.2 a idxA hlkA (Std.HashSet.contains_iff_mem.mp hm0Ok.1) b hbCore
                      (fun idxB hlkB hmem => hnone ⟨idxB, hlkB, hmem⟩) hent
                exact ⟨idxB, hlkB, hlabelListOfCheck hctxSat hm0Ok.2 h0lt idxB hmemB⟩
    obtain ⟨ll0, hfwEq, hsatA, hidxInLL⟩ := hfirst
    rw [hfwEq] at hmod
    simp only [Bool.and_eq_true] at hmod
    obtain ⟨⟨⟨⟨⟨⟨hbaseAll, hsatModAll⟩, hrefsAll⟩, hsatRefsAll⟩, hmodsAll⟩, hextraAll⟩, hcompAll⟩ := hmod
    refine ⟨⟨(fun h => by cases h), (fun hunsat => by
      obtain ⟨i, hm, x, hx⟩ := hsatA; exact False.elim (hunsat i hm x hx))⟩,
      fun _ => ⟨hsatA, fun b => ?_⟩⟩
    simp only [CoupledClassCert.allSubs]
    rw [← Array.foldl_toList, mem_foldl_push_extra]
    constructor
    · rintro (hbSat | ⟨e, heMem, rfl⟩)
      · have hsigB := subsumers_mem_signature core res sig idxA hbSat
        exact ⟨(mem_coupledBuildSigSet namedClasses b).mp hsigB,
          fun i hm x hx => satFacts_subsumers_sound core i res sig (hfacts i hm) hlkA hbSat x hx⟩
      · have heOk := Coupled.array_all_sound hextraAll e heMem
        simp only [Bool.and_eq_true, beq_iff_eq] at heOk
        exact ⟨(mem_coupledBuildSigSet namedClasses e.1).mp (Std.HashSet.contains_iff_mem.mp heOk.1.1),
          checkIntRefute_entails core res.state hfacts hlkA heOk.1.2 heOk.2⟩
    · rintro ⟨hbMem, hent⟩
      obtain ⟨hbCore, _⟩ := hclsCore b hbMem
      have hsigB := (mem_coupledBuildSigSet namedClasses b).mpr hbMem
      obtain ⟨idxB, hlkB, hidxBInLL⟩ := hidxInLL b hbCore hent
      have hidxBCpt : core.concept idxB = .lit b true :=
        core.concept_eq_of_getElem? (Table.lookup_spec hlkB)
      have hchkB := Coupled.array_all_sound hcompAll idxB hidxBInLL
      rw [hidxBCpt] at hchkB; dsimp only at hchkB
      rw [Std.HashSet.contains_iff_mem.mpr hsigB, Bool.not_true, Bool.false_or] at hchkB
      have hnotBaseAny : (baseRefs.any fun v => !(stBase.labels.getD v {}).contains idxB) = false := by
        cases hany : (baseRefs.any fun v => !(stBase.labels.getD v {}).contains idxB) with
        | false => rfl
        | true =>
          obtain ⟨k, hklt, hkc⟩ := Array.any_eq_true.mp hany
          have hvMem : baseRefs[k] ∈ baseRefs.toList := Array.mem_def.mp (Array.getElem_mem hklt)
          have hvOk := Coupled.array_all_sound hbaseAll baseRefs[k] hvMem
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hvOk
          have hvAct : ActiveNode stBase critBase baseRefs[k] := ⟨hvOk.1.1.1.1, hvOk.1.1.1.2, hvOk.1.1.2⟩
          obtain ⟨idxB', hlkB', hmemB'⟩ := (hbaseNodeSpec hvAct hvOk.1.2
            (Std.HashSet.contains_iff_mem.mp hvOk.2)).2 b hbCore hent
          have heq : idxB' = idxB := Option.some.inj (hlkB'.symm.trans hlkB)
          subst heq
          rw [Std.HashSet.contains_iff_mem.mpr hmemB'] at hkc; cases hkc
      have hnotSatModAny : (satModelRefs.any (satModelRefLacks satModels idxB)) = false := by
        cases hany : (satModelRefs.any (satModelRefLacks satModels idxB)) with
        | false => rfl
        | true =>
          obtain ⟨k, hklt, hkc⟩ := Array.any_eq_true.mp hany
          have hrefMem : satModelRefs[k] ∈ satModelRefs.toList := Array.mem_def.mp (Array.getElem_mem hklt)
          have hrefOk := Coupled.array_all_sound hsatModAll satModelRefs[k] hrefMem
          cases hsm : satModels[satModelRefs[k].1]? with
          | none => unfold satModelRefLacks at hkc; rw [hsm] at hkc; cases hkc
          | some m =>
            unfold satModelRefLacks at hkc; rw [hsm] at hkc hrefOk; dsimp only at hkc hrefOk
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hrefOk
            have hvAct : ActiveNode m.1 m.2 satModelRefs[k].2 := ⟨hrefOk.1.1.1, hrefOk.1.1.2, hrefOk.1.2⟩
            obtain ⟨idxB', hlkB', hmemB'⟩ := (hsatModNodeSpec (hgetMem hsm) hvAct
              (Std.HashSet.contains_iff_mem.mp hrefOk.2)).2 b hbCore hent
            have heq : idxB' = idxB := Option.some.inj (hlkB'.symm.trans hlkB)
            subst heq
            rw [Std.HashSet.contains_iff_mem.mpr hmemB'] at hkc; cases hkc
      have hnotRefAny : (sharedRefs.any (refLacks sharedModels idxB)) = false := by
        cases hany : (sharedRefs.any (refLacks sharedModels idxB)) with
        | false => rfl
        | true =>
          obtain ⟨k, hklt, hkc⟩ := Array.any_eq_true.mp hany
          have hrefMem : sharedRefs[k] ∈ sharedRefs.toList := Array.mem_def.mp (Array.getElem_mem hklt)
          have hrefOk := Coupled.array_all_sound hrefsAll sharedRefs[k] hrefMem
          cases hsm : sharedModels[sharedRefs[k].1]? with
          | none => unfold refLacks at hkc; rw [hsm] at hkc; cases hkc
          | some g =>
            unfold refLacks at hkc; rw [hsm] at hkc hrefOk; dsimp only at hkc hrefOk
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hrefOk
            have hgCheck := hsharedOk g (hgetMem hsm)
            have hnotIn : ∀ idxB', core.table.lookup (.lit b true) = some idxB' →
                idxB' ∉ g.labels.getD sharedRefs[k].2 {} := by
              intro idxB' hlkB' hmem'
              have heq : idxB' = idxB := Option.some.inj (hlkB'.symm.trans hlkB)
              subst heq
              rw [Std.HashSet.contains_iff_mem.mpr hmem'] at hkc; cases hkc
            exact False.elim ((checkLocalModel_sat_and_nonEntails_at core hcertCore hctx hgCheck
              sharedRefs[k].2 hrefOk.1.1 (by simp [localRootOk, LocalGraph.mayLean, hrefOk.1.2])).2.2 a idxA hlkA
              (Std.HashSet.contains_iff_mem.mp hrefOk.2) b hbCore hnotIn hent)
      have hnotSatRefAny : (satSharedRefs.any (refLacks satSharedModels idxB)) = false := by
        cases hany : (satSharedRefs.any (refLacks satSharedModels idxB)) with
        | false => rfl
        | true =>
          obtain ⟨k, hklt, hkc⟩ := Array.any_eq_true.mp hany
          have hrefMem : satSharedRefs[k] ∈ satSharedRefs.toList := Array.mem_def.mp (Array.getElem_mem hklt)
          have hrefOk := Coupled.array_all_sound hsatRefsAll satSharedRefs[k] hrefMem
          cases hsm : satSharedModels[satSharedRefs[k].1]? with
          | none => unfold refLacks at hkc; rw [hsm] at hkc; cases hkc
          | some g =>
            unfold refLacks at hkc; rw [hsm] at hkc hrefOk; dsimp only at hkc hrefOk
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hrefOk
            have hgCheck := hsatSharedOk g (hgetMem hsm)
            have hnotIn : ∀ idxB', core.table.lookup (.lit b true) = some idxB' →
                idxB' ∉ g.labels.getD satSharedRefs[k].2 {} := by
              intro idxB' hlkB' hmem'
              have heq : idxB' = idxB := Option.some.inj (hlkB'.symm.trans hlkB)
              subst heq
              rw [Std.HashSet.contains_iff_mem.mpr hmem'] at hkc; cases hkc
            exact False.elim ((checkLocalModel_sat_and_nonEntails_at core hcertCore hctxSat hgCheck
              satSharedRefs[k].2 hrefOk.1.1 (by simp [localRootOk, LocalGraph.mayLean, hrefOk.1.2])).2.2 a idxA hlkA
              (Std.HashSet.contains_iff_mem.mp hrefOk.2) b hbCore hnotIn hent)
      have hnotModAny : (models.any fun g => !(g.labels.getD 0 {}).contains idxB) = false := by
        cases hany : (models.any fun g => !(g.labels.getD 0 {}).contains idxB) with
        | false => rfl
        | true =>
          obtain ⟨k, hklt, hkc⟩ := Array.any_eq_true.mp hany
          have hgMem : models[k] ∈ models.toList := Array.mem_def.mp (Array.getElem_mem hklt)
          have hgOk := Bool.and_eq_true_iff.mp (Coupled.array_all_sound hmodsAll models[k] hgMem)
          have hnotIn : ∀ idxB', core.table.lookup (.lit b true) = some idxB' →
              idxB' ∉ models[k].labels.getD 0 {} := by
            intro idxB' hlkB' hmem'
            have heq : idxB' = idxB := Option.some.inj (hlkB'.symm.trans hlkB)
            subst heq
            rw [Std.HashSet.contains_iff_mem.mpr hmem'] at hkc; cases hkc
          exact False.elim ((checkLocalModel_sat_and_nonEntails core hcertCore hctxSat hgOk.2).2.2
            a idxA hlkA (Std.HashSet.contains_iff_mem.mp hgOk.1) b hbCore hnotIn hent)
      rw [hnotBaseAny, hnotSatModAny, hnotRefAny, hnotSatRefAny, hnotModAny,
          Bool.or_false, Bool.or_false, Bool.or_false, Bool.or_false, Bool.or_false] at hchkB
      have hmemK := Std.HashSet.contains_iff_mem.mp hchkB
      rw [← Array.foldl_toList, mem_foldl_insert_extra, ← Array.foldl_toList,
          mem_foldl_insert_set] at hmemK
      rcases hmemK with (h0 | hsat) | hex
      · simp at h0
      · exact .inl hsat
      · exact .inr hex

private theorem coupledNormalizeData_models_iff (p : Problem) :
    (∃ i : Interpretation datatypeMap, (coupledNormalizeData p).Models i) ↔
    (∃ i : Interpretation datatypeMap, p.Models i) := by
  unfold coupledNormalizeData
  split
  · exact Iff.rfl
  · cases h : encodeWiderData p with
    | none => exact Iff.rfl
    | some q => exact encodeWiderData_models_iff h

private theorem coupledNormalizeData_entails_unsat_iff (p : Problem) (a : IRI) :
    (∀ i : Interpretation datatypeMap, (coupledNormalizeData p).Models i → ∀ x, ¬ i.classes a x) ↔
    (∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) := by
  unfold coupledNormalizeData
  split
  · exact Iff.rfl
  · cases h : encodeWiderData p with
    | none => exact Iff.rfl
    | some q => exact encodeWiderData_entails_unsat_iff h a

private theorem coupledNormalizeData_entails_subClass_iff (p : Problem) (a b : IRI) :
    (∀ i : Interpretation datatypeMap, (coupledNormalizeData p).Models i → ∀ x, i.classes a x → i.classes b x) ↔
    (∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) := by
  unfold coupledNormalizeData
  split
  · exact Iff.rfl
  · cases h : encodeWiderData p with
    | none => exact Iff.rfl
    | some q => exact encodeWiderData_entails_subClass_iff h a b

private theorem satSeedSpec_of_pure {SatP : Prop} {UnsatP : IRI → Prop} {SubP : IRI → IRI → Prop}
    {namedClasses : List IRI} {h : ClassHierarchy}
    (hp : (h.consistent = false → ¬ SatP) ∧
      (h.consistent = true →
        SatP ∧
        (∀ c, c ∈ h.unsatisfiable ↔ c ∈ namedClasses ∧ UnsatP c) ∧
        (∀ a b, (a, b) ∈ h.subsumptions ↔ a ∈ namedClasses ∧ b ∈ namedClasses ∧ SubP a b))) :
    SatSeedSpec SatP UnsatP SubP namedClasses { pureHierarchy? := some h } := by
  refine ⟨⟨fun a ha => by simp at ha, fun a b hb => by simp at hb, fun hc => by cases hc⟩, ?_⟩
  intro h' hh'
  injection hh' with hEq
  subst hEq
  exact hp

private theorem coupledBuildPartialSeed_spec {SatP : Prop} {UnsatP : IRI → Prop}
    {SubP : IRI → IRI → Prop} (namedClasses : List IRI)
    (certsList : List (IRI × Option VerifiedClassOut))
    (hEntry : ∀ ac ∈ certsList, ac.1 ∈ namedClasses ∧
      ∀ out, ac.2 = some out →
        (out.isUnsat = true → UnsatP ac.1) ∧
        (out.isUnsat = false → SatP ∧ ¬ UnsatP ac.1 ∧
          ∀ b, b ∈ out.allSubs.toList ↔ b ∈ namedClasses ∧ SubP ac.1 b)) :
    SatSeedSpec SatP UnsatP SubP namedClasses (coupledBuildPartialSeed certsList) := by
  have hstep : ∀ (xs : List (IRI × Option VerifiedClassOut))
      (cl : Array IRI) (nc : Std.HashSet IRI) (ks : Std.HashMap IRI (Array IRI)) (cc : Nat),
      (∀ a ∈ cl, a ∈ namedClasses ∧ UnsatP a) →
      (∀ a, ∀ b ∈ ks.getD a #[], a ∈ namedClasses ∧ b ∈ namedClasses ∧ SubP a b) →
      (∀ a ∈ nc, a ∈ namedClasses ∧ SatP ∧ ¬ UnsatP a ∧
        ∀ b ∈ namedClasses, SubP a b ↔ b ∈ ks.getD a #[]) →
      (∀ ac ∈ xs, ac.1 ∈ namedClasses ∧
        ∀ out, ac.2 = some out →
          (out.isUnsat = true → UnsatP ac.1) ∧
          (out.isUnsat = false → SatP ∧ ¬ UnsatP ac.1 ∧
            ∀ b, b ∈ out.allSubs.toList ↔ b ∈ namedClasses ∧ SubP ac.1 b)) →
      let r := xs.foldl (init := (cl, nc, ks, cc)) fun (cl, nc, ks, cc) ac =>
        match ac.2 with
        | some out =>
          if out.isUnsat then (cl.push ac.1, nc, ks, cc)
          else (cl, nc.insert ac.1, ks.insert ac.1 out.allSubs, cc)
        | none => (cl, nc, ks, cc + 1)
      (∀ a ∈ r.1, a ∈ namedClasses ∧ UnsatP a) ∧
      (∀ a, ∀ b ∈ r.2.2.1.getD a #[], a ∈ namedClasses ∧ b ∈ namedClasses ∧ SubP a b) ∧
      (∀ a ∈ r.2.1, a ∈ namedClasses ∧ SatP ∧ ¬ UnsatP a ∧
        ∀ b ∈ namedClasses, SubP a b ↔ b ∈ r.2.2.1.getD a #[]) := by
    intro xs
    induction xs with
    | nil =>
      intro cl nc ks cc hcl hks hnc _
      exact ⟨hcl, hks, hnc⟩
    | cons ac rest ih =>
      intro cl nc ks cc hcl hks hnc hxs
      have hac := hxs ac (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, _ := fun x hx => hxs x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons]
      cases h2 : ac.2 with
      | none => exact ih cl nc ks (cc + 1) hcl hks hnc hrest
      | some out =>
        obtain ⟨huns, hsat⟩ := hac.2 out h2
        cases hu : out.isUnsat with
        | true =>
          simp only [hu, ↓reduceIte]
          refine ih (cl.push ac.1) nc ks cc ?_ hks hnc hrest
          intro a ha
          rw [Array.mem_push] at ha
          rcases ha with ha0 | rfl
          · exact hcl a ha0
          · exact ⟨hac.1, huns hu⟩
        | false =>
          simp only [hu, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hSatP, hnotU, hsubs⟩ := hsat hu
          have hks' : ∀ a, ∀ b ∈ (ks.insert ac.1 out.allSubs).getD a #[],
              a ∈ namedClasses ∧ b ∈ namedClasses ∧ SubP a b := by
            intro a b hb
            rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert] at hb
            by_cases heq : (ac.1 == a) = true
            · rw [heq, ite_eq_left rfl, Option.getD_some] at hb
              have haEq := beq_iff_eq.mp heq
              subst haEq
              have hbL : b ∈ out.allSubs.toList := Array.mem_def.mp hb
              exact ⟨hac.1, (hsubs b).mp hbL⟩
            · rw [ite_eq_right heq, ← Std.HashMap.getD_eq_getD_getElem?] at hb
              exact hks a b hb
          have hnc' : ∀ a ∈ nc.insert ac.1, a ∈ namedClasses ∧ SatP ∧ ¬ UnsatP a ∧
              ∀ b ∈ namedClasses, SubP a b ↔ b ∈ (ks.insert ac.1 out.allSubs).getD a #[] := by
            intro a ha
            rw [Std.HashSet.mem_insert, beq_iff_eq] at ha
            by_cases heq : (ac.1 == a) = true
            · have haEq := beq_iff_eq.mp heq
              subst haEq
              refine ⟨hac.1, hSatP, hnotU, fun b hb => ?_⟩
              rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert,
                  heq, ite_eq_left rfl, Option.getD_some]
              exact ⟨fun hs => Array.mem_def.mpr ((hsubs b).mpr ⟨hb, hs⟩),
                     fun hm => ((hsubs b).mp (Array.mem_def.mp hm)).2⟩
            · have haNe : ac.1 ≠ a := fun h => heq (beq_iff_eq.mpr h)
              have ha0 : a ∈ nc := by
                rcases ha with rfl | h0
                · exact absurd rfl haNe
                · exact h0
              obtain ⟨haM, hS, hU, hIff⟩ := hnc a ha0
              refine ⟨haM, hS, hU, fun b hb => ?_⟩
              rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert,
                  ite_eq_right heq, ← Std.HashMap.getD_eq_getD_getElem?]
              exact hIff b hb
          exact ih cl (nc.insert ac.1) (ks.insert ac.1 out.allSubs) cc hcl hks' hnc' hrest
  let r : Array IRI × Std.HashSet IRI × Std.HashMap IRI (Array IRI) × Nat :=
    certsList.foldl (init := (#[], {}, {}, 0)) fun (cl, nc, ks, cc) ac =>
      match ac.2 with
      | some out =>
        if out.isUnsat then (cl.push ac.1, nc, ks, cc)
        else (cl, nc.insert ac.1, ks.insert ac.1 out.allSubs, cc)
      | none => (cl, nc, ks, cc + 1)
  obtain ⟨hcl, hks, hnc⟩ := hstep certsList #[] {} {} 0
    (fun a ha => by simp at ha) (fun a b hb => by simp at hb) (fun a ha => by simp at ha) hEntry
  unfold coupledBuildPartialSeed
  dsimp only
  refine ⟨⟨hcl, hks, fun _ => ⟨fun a ha => ?_, fun hne => ?_⟩⟩, fun _ hh => by cases hh⟩
  · obtain ⟨haM, _, hU, hIff⟩ := hnc a ha
    exact ⟨haM, hU, hIff⟩
  · have hsz : r.2.1.toList ≠ [] := by
      intro hnil
      have hlen : r.2.1.size = 0 := by rw [← Std.HashSet.length_toList, hnil]; rfl
      have hne' : r.2.1.isEmpty = false := hne
      rw [Std.HashSet.isEmpty_eq_size_eq_zero, hlen] at hne'
      cases hne'
    cases htl : r.2.1.toList with
    | nil => exact absurd htl hsz
    | cons a _ =>
      have ha : a ∈ r.2.1 := Std.HashSet.mem_toList.mp (htl ▸ List.mem_cons_self ..)
      exact (hnc a ha).2.1

private theorem coupledSolveAndVerify_spec
    {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (solveFn : IRI → Option CoupledClassCert)
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index stBase critBase ctxBase = true)
    (hllLt : ∀ v < res.state.rep.size,
      stBase.labelList.getD v #[] = res.state.labelList.getD v #[])
    (hsharedOk : ∀ g ∈ sharedModels.toList,
      checkLocalModel core core.index stBase critBase ctxBase g false = true)
    (hsatSharedOk : ∀ g ∈ satSharedModels.toList,
      checkLocalModel core core.index stSat critSat ctxSat g false = true)
    (hctxSat : certLocalCertCtx core core.index stSat critSat ctxSat = true)
    (satModels : Array (State × Array Bool))
    (hsatModsOk : ∀ m ∈ satModels.toList, certifySatClosedStrict core m.1 m.2 = true) :
    ∀ a ∈ namedClasses, ∀ out,
      coupledSolveAndVerify core core.index res stBase critBase sharedModels satSharedModels stSat critSat ctxSat
        (buildSignatureSet namedClasses) solveFn a satModels = some out →
      (out.isUnsat = true ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
      (out.isUnsat = false →
        (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
        ∀ b, b ∈ out.allSubs.toList ↔
          b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
      (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i) := by
  intro a haMem out hvfa
  dsimp only [coupledSolveAndVerify] at hvfa
  cases hsol : solveFn a with
  | none => rw [hsol] at hvfa; cases hvfa
  | some cert =>
    rw [hsol] at hvfa; dsimp only at hvfa
    cases hvc : verifyClassCert core core.index res stBase critBase sharedModels satSharedModels stSat critSat ctxSat
        (buildSignatureSet namedClasses) a cert satModels with
    | false => rw [hvc] at hvfa; simp at hvfa
    | true =>
      rw [hvc] at hvfa; simp only [↓reduceIte, Option.some.injEq] at hvfa
      subst hvfa
      have hsp := verifyClassCert_spec core namedClasses res stBase critBase ctxBase sharedModels satSharedModels stSat critSat ctxSat
        satModels hfacts hclsCore hcertCore hctx hllLt hsharedOk hsatSharedOk hctxSat hsatModsOk haMem hvc
      refine ⟨hsp.1, hsp.2, fun hcs => ?_⟩
      cases cert with
      | critSat _ _ _ _ _ _ _ _ =>
        obtain ⟨i, hm, _, _⟩ := (hsp.2 rfl).1
        exact ⟨i, hm⟩
      | clashedSat | nonCritSat _ _ | critUnsat _ _ => cases hcs

private theorem coupledSolveAndVerifyWithFallback_spec
    {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (sharedModels : Array LocalGraph)
    (satSharedModels : Array LocalGraph)
    (stSat : State) (critSat : Array Bool) (ctxSat : LocalCertCtx)
    (solveSat solveBase : IRI → Option CoupledClassCert)
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index stBase critBase ctxBase = true)
    (hllLt : ∀ v < res.state.rep.size,
      stBase.labelList.getD v #[] = res.state.labelList.getD v #[])
    (hsharedOk : ∀ g ∈ sharedModels.toList,
      checkLocalModel core core.index stBase critBase ctxBase g false = true)
    (hsatSharedOk : ∀ g ∈ satSharedModels.toList,
      checkLocalModel core core.index stSat critSat ctxSat g false = true)
    (hctxSat : certLocalCertCtx core core.index stSat critSat ctxSat = true)
    (satModels : Array (State × Array Bool))
    (hsatModsOk : ∀ m ∈ satModels.toList, certifySatClosedStrict core m.1 m.2 = true) :
    ∀ a ∈ namedClasses, ∀ out,
      coupledSolveAndVerifyWithFallback core core.index res stBase critBase ctxBase sharedModels satSharedModels stSat critSat ctxSat
        (buildSignatureSet namedClasses) solveSat solveBase a satModels = some out →
      (out.isUnsat = true ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
      (out.isUnsat = false →
        (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
        ∀ b, b ∈ out.allSubs.toList ↔
          b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
      (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i) := by
  intro a haMem out hvfa
  unfold coupledSolveAndVerifyWithFallback at hvfa
  cases h1 : coupledSolveAndVerify core core.index res stBase critBase sharedModels satSharedModels stSat critSat ctxSat
      (buildSignatureSet namedClasses) solveSat a satModels with
  | some out1 =>
    rw [h1] at hvfa; simp only [Option.some.injEq] at hvfa; subst hvfa
    exact coupledSolveAndVerify_spec core namedClasses res stBase critBase ctxBase sharedModels satSharedModels stSat critSat ctxSat
      solveSat hfacts hclsCore hcertCore hctx hllLt hsharedOk hsatSharedOk hctxSat satModels hsatModsOk a haMem out1 h1
  | none =>
    rw [h1] at hvfa
    exact coupledSolveAndVerify_spec core namedClasses res stBase critBase ctxBase sharedModels #[] stBase critBase ctxBase
      solveBase hfacts hclsCore hcertCore hctx hllLt hsharedOk (fun _ h => by simp at h) hctx satModels hsatModsOk a haMem out hvfa

private theorem coupledFinalize_spec {SatP : Prop} {UnsatP : IRI → Prop} {SubP : IRI → IRI → Prop}
    {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    (vf : IRI → Option VerifiedClassOut) {numWorkers : Nat} {s : SatSeedResult}
    (hmodels : SatP ↔ ∃ i : Interpretation datatypeMap, p.Models i)
    (hunsatEq : ∀ c ∈ namedClasses,
      UnsatP c ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes c x)
    (hsubEq : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
      SubP a b ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index stBase critBase ctxBase = true)
    (hvfSpec : ∀ a ∈ namedClasses, ∀ out, vf a = some out →
      (out.isUnsat = true ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
      (out.isUnsat = false →
        (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
        ∀ b, b ∈ out.allSubs.toList ↔
          b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
      (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i))
    (hfin : coupledFinalize core stBase critBase namedClasses
      (namedClasses.map fun a => (a, vf a)) numWorkers = some s) :
    SatSeedSpec SatP UnsatP SubP namedClasses s := by
  unfold coupledFinalize at hfin
  dsimp only at hfin
  cases hboth : (((namedClasses.map fun a => (a, vf a)).all fun ac => ac.2.isSome) &&
      (coupledHasRootNodeState core stBase critBase ||
        (namedClasses.map fun a => (a, vf a)).any fun ac =>
          match ac.2 with | some out => out.isCritSat | none => false)) with
  | false =>
    change (if (((namedClasses.map fun a => (a, vf a)).all fun ac => ac.2.isSome) &&
        (coupledHasRootNodeState core stBase critBase ||
          (namedClasses.map fun a => (a, vf a)).any fun ac =>
            match ac.2 with | some out => out.isCritSat | none => false))
      then _ else some (coupledBuildPartialSeed (namedClasses.map fun a => (a, vf a)))) = some s at hfin
    simp only [hboth, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfin
    subst hfin
    refine coupledBuildPartialSeed_spec namedClasses _ ?_
    intro ac hac
    obtain ⟨a, haMem, rfl⟩ := List.mem_map.mp hac
    refine ⟨haMem, fun out hvfa => ?_⟩
    obtain ⟨huns, hsat, _⟩ := hvfSpec a haMem out hvfa
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · rw [hunsatEq a haMem]
      exact huns.mp hu
    · obtain ⟨⟨i, hm, x, hx⟩, hsubs⟩ := hsat hu
      refine ⟨hmodels.mpr ⟨i, hm⟩, fun hU => ?_, fun b => ?_⟩
      · exact (hunsatEq a haMem).mp hU i hm x hx
      · rw [hsubs b]
        exact ⟨fun ⟨hbM, hent⟩ => ⟨hbM, (hsubEq a haMem b hbM).mpr hent⟩,
               fun ⟨hbM, hent⟩ => ⟨hbM, (hsubEq a haMem b hbM).mp hent⟩⟩
  | true =>
    change (if (((namedClasses.map fun a => (a, vf a)).all fun ac => ac.2.isSome) &&
        (coupledHasRootNodeState core stBase critBase ||
          (namedClasses.map fun a => (a, vf a)).any fun ac =>
            match ac.2 with | some out => out.isCritSat | none => false))
      then _ else _) = some s at hfin
    simp only [hboth, ↓reduceIte, Option.some.injEq] at hfin
    subst hfin
    obtain ⟨hallSome, hcons⟩ := Bool.and_eq_true_iff.mp hboth
    have hallOk : ∀ a ∈ namedClasses, ∃ out, vf a = some out ∧
        ((out.isUnsat = true ↔
          ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
         (out.isUnsat = false →
          (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
          ∀ b, b ∈ out.allSubs.toList ↔
            b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
         (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i)) := by
      intro a ha
      have hsome := List.all_eq_true.mp hallSome (a, vf a) (List.mem_map_of_mem ha)
      cases hvfa : vf a with
      | none => rw [hvfa] at hsome; cases hsome
      | some out => exact ⟨out, rfl, hvfSpec a ha out hvfa⟩
    apply satSeedSpec_of_pure
    have hmapSpec := certMap_lookup_of_allOk namedClasses vf _ hallOk
    have hsatO : SatP := by
      rw [hmodels]
      rcases Bool.or_eq_true_iff.mp hcons with hactAny | hcritAny
      · unfold coupledHasRootNodeState at hactAny
        obtain ⟨v, hvRange, hvAct⟩ := List.any_eq_true.mp hactAny
        have hvLt : v < stBase.rep.size := List.mem_range.mp hvRange
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvAct
        obtain ⟨⟨hvCl, hvCr⟩, hvRoot⟩ := hvAct
        have hcoreP := certifyCoreProblem_sound core hcertCore
        have hclB := certLocalCertCtx_satClosed core hcoreP hctx
        obtain ⟨hm, _, _⟩ := unravel_root_sat_and_complete core hclB hcoreP ⟨hvLt, hvCr, hvCl⟩
          (certLocalCertCtx_rootSomeOk core hcoreP hctx _ ⟨hvLt, hvCr, hvCl⟩ hvRoot)
        exact ⟨_, hm⟩
      · obtain ⟨ac, hacMem, hacSat⟩ := List.any_eq_true.mp hcritAny
        obtain ⟨a, haMem, rfl⟩ := List.mem_map.mp hacMem
        obtain ⟨out, hvfa, _, _, hcs⟩ := hallOk a haMem
        rw [hvfa] at hacSat
        dsimp only at hacSat
        exact hcs hacSat
    refine ⟨fun hc => Bool.noConfusion hc, fun _ => ⟨hsatO, ?_, ?_⟩⟩
    · intro c
      simp only [buildHierarchy, List.mem_filter]
      constructor
      · rintro ⟨hcMem, hcl⟩
        obtain ⟨out, hget, huns, _, _⟩ := hmapSpec c hcMem
        rw [hget] at hcl
        dsimp only at hcl
        refine ⟨hcMem, ?_⟩
        rw [hunsatEq c hcMem]
        exact huns.mp hcl
      · rintro ⟨hcMem, hent⟩
        obtain ⟨out, hget, huns, _, _⟩ := hmapSpec c hcMem
        rw [hunsatEq c hcMem] at hent
        refine ⟨hcMem, ?_⟩
        rw [hget]
        dsimp only
        exact huns.mpr hent
    · intro a b
      simp only [mem_buildHierarchy]
      constructor
      · rintro ⟨a', ha'Mem, hab⟩
        obtain ⟨out, hget, huns, hsat, _⟩ := hmapSpec a' ha'Mem
        rw [hget] at hab
        dsimp only at hab
        by_cases hu : out.isUnsat = true
        · simp only [hu, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
          obtain ⟨b', hb'Mem, haEq, hbEq⟩ := hab
          subst haEq hbEq
          refine ⟨ha'Mem, hb'Mem, ?_⟩
          rw [hsubEq a' ha'Mem b' hb'Mem]
          intro i hm x hx
          exact False.elim (huns.mp hu i hm x hx)
        · have huF : out.isUnsat = false := Bool.eq_false_iff.mpr hu
          simp only [huF, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
          obtain ⟨b', hb'Sub, haEq, hbEq⟩ := hab
          subst haEq hbEq
          obtain ⟨hbMem, hentP⟩ := (hsat huF).2 b' |>.mp hb'Sub
          refine ⟨ha'Mem, hbMem, ?_⟩
          rw [hsubEq a' ha'Mem b' hbMem]
          exact hentP
      · rintro ⟨haMem, hbMem, hent⟩
        obtain ⟨out, hget, _, hsat, _⟩ := hmapSpec a haMem
        refine ⟨a, haMem, ?_⟩
        rw [hget]
        dsimp only
        by_cases hu : out.isUnsat = true
        · simp only [hu, ↓reduceIte, List.mem_map]; exact ⟨b, hbMem, rfl⟩
        · have huF : out.isUnsat = false := Bool.eq_false_iff.mpr hu
          simp only [huF, Bool.false_eq_true, ↓reduceIte, List.mem_map]
          rw [hsubEq a haMem b hbMem] at hent
          exact ⟨b, (hsat huF).2 b |>.mpr ⟨hbMem, hent⟩, rfl⟩

/-- What a graft that was certified as a base model satisfies. -/
private theorem coupledCertifyABoxGraft_spec {p : Problem} (core : CoreTBox p) (res : Result) (g : LocalGraph)
    (ctxBase : LocalCertCtx) (hllEq : res.state.labelList.size = res.state.rep.size)
    {st2 : State} {crit2 : Array Bool} {ctx2 : LocalCertCtx}
    (hcg : coupledCertifyABoxGraft core core.index res g (some ctxBase) = some (st2, crit2, ctx2)) :
    certLocalCertCtx core core.index st2 crit2 ctx2 = true ∧
      ∀ v < res.state.rep.size, st2.labelList.getD v #[] = res.state.labelList.getD v #[] := by
  rw [coupledCertifyABoxGraft_eq] at hcg
  dsimp only at hcg
  cases hchk : certLocalCertCtx core core.index
      (graftStateWithNodeOf res.state res.critical g).1
      (graftStateWithNodeOf res.state res.critical g).2
      (buildLocalCertCtx core core.index
        (graftStateWithNodeOf res.state res.critical g).1
        (graftStateWithNodeOf res.state res.critical g).2 (some ctxBase)) with
  | false => rw [hchk] at hcg; simp at hcg
  | true =>
    rw [hchk] at hcg; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcg
    obtain ⟨rfl, rfl, rfl⟩ := hcg
    exact ⟨hchk, fun v hv => graftStateWithNodeOf_labelList_lt res.state res.critical g hllEq hv⟩

private theorem coupledRetryAltBases_spec {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (res : Result)
    (critBase : Array Bool) (ctxBase : LocalCertCtx) (sctxUnsat : CoupledSearchCtx)
    (params : CoupledParams) (failPrems : IRI → Array Nat)
    (hyp? : Option Hypertableau.HypFallback) (numWorkers : Nat) (turns : List Nat)
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true) :
    ∀ (fuel : Nat) (tried : List IRI) (vf : IRI → Option VerifiedClassOut),
      (∀ a ∈ namedClasses, ∀ out, vf a = some out →
        (out.isUnsat = true ↔
          ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
        (out.isUnsat = false →
          (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
          ∀ b, b ∈ out.allSubs.toList ↔
            b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
        (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i)) →
      ∃ vf' : IRI → Option VerifiedClassOut,
        coupledRetryAltBases core core.index res critBase ctxBase sctxUnsat params
          (buildSignatureSet namedClasses) failPrems hyp? numWorkers turns tried fuel (namedClasses.map fun a => (a, vf a)) =
          namedClasses.map (fun a => (a, vf' a)) ∧
        (∀ a ∈ namedClasses, ∀ out, vf' a = some out →
          (out.isUnsat = true ↔
            ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
          (out.isUnsat = false →
            (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
            ∀ b, b ∈ out.allSubs.toList ↔
              b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
          (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro tried vf hvf; exact ⟨vf, by unfold coupledRetryAltBases; rfl, hvf⟩
  | succ n ih =>
    intro tried vf hvf
    unfold coupledRetryAltBases
    simp only [Observability.timed]
    by_cases hllS : (res.state.labelList.size != res.state.rep.size) = true
    · simp only [hllS, ↓reduceIte]; exact ⟨vf, rfl, hvf⟩
    · have hllEq : res.state.labelList.size = res.state.rep.size := by
        simpa [bne_iff_ne] using hllS
      simp only [hllS, Bool.false_eq_true, ↓reduceIte]
      cases hfind : (namedClasses.map fun a => (a, vf a)).find? (fun ac => ac.2.isNone && !tried.contains ac.1) with
      | none => exact ⟨vf, rfl, hvf⟩
      | some ac0 =>
        rcases ac0 with ⟨a0, _⟩
        by_cases hemp : (failPrems a0).isEmpty = true
        · simp only [hemp, ↓reduceIte]; exact ⟨vf, rfl, hvf⟩
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
          cases hbm : buildAltBaseGraph core res critBase sctxUnsat params
              (buildSignatureSet namedClasses) a0 (failPrems a0) (namedClasses.map fun a => (a, vf a)) with
          | none => exact ih (a0 :: tried) vf hvf
          | some g2 =>
            dsimp only
            cases hcg : coupledCertifyABoxGraft core core.index res g2 (some ctxBase) with
            | none => exact ih (a0 :: tried) vf hvf
            | some tup =>
              rcases tup with ⟨st2, crit2, ctx2⟩
              dsimp only
              have hcgSpec := coupledCertifyABoxGraft_spec core res g2 ctxBase hllEq hcg
              let sctx2 := coupledSearchCtxP params core core.index st2 crit2 ctx2
                (some res.state.rep.size) (some res.state.nodeOf)
              let baseIdx2 := buildBaseModelIndex core core.index res st2 crit2
              let solve2 := fun x => solveOneClassCoupled core params res st2 crit2 baseIdx2 #[] #[] sctx2 sctxUnsat {}
                (buildSignatureSet namedClasses) turns x hyp?
              let vf2 := coupledSolveAndVerify core core.index res st2 crit2 #[] #[] st2 crit2 ctx2
                (buildSignatureSet namedClasses) solve2
              have hvf2Spec := coupledSolveAndVerify_spec core namedClasses res st2 crit2 ctx2 #[] #[] st2 crit2 ctx2 solve2
                hfacts hclsCore hcertCore hcgSpec.1 hcgSpec.2 (fun _ h => by simp at h) (fun _ h => by simp at h) hcgSpec.1 #[] (fun _ h => by simp at h)
              let vfMerged : IRI → Option VerifiedClassOut := fun a =>
                match vf a with | some out => some out | none => vf2 a
              have hmapEq : (namedClasses.map fun a => (a, vf a)).map
                  (fillMissingCert vf2) =
                  namedClasses.map (fun a => (a, vfMerged a)) := by
                rw [List.map_map]
                apply List.map_congr_left
                intro a _; dsimp [vfMerged, fillMissingCert]; cases vf a <;> rfl
              rw [mapParallel_eq, hmapEq]
              apply ih (a0 :: tried) vfMerged
              intro a haMem out hm
              dsimp only [vfMerged] at hm
              cases h1 : vf a with
              | some out1 =>
                rw [h1] at hm; simp only [Option.some.injEq] at hm; subst hm
                exact hvf a haMem out1 h1
              | none =>
                rw [h1] at hm
                exact hvf2Spec a haMem out hm

/-- A class that `settleOnOwnBase` settles has a certificate that was checked on a certified base model. -/
private theorem settleOnOwnBase_spec {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (res : Result) (ctxBase : LocalCertCtx) (sctxUnsat : CoupledSearchCtx)
    (hyp? : Option Hypertableau.HypFallback) (params : CoupledParams) (individuals : Array Nat) (turn : Nat)
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true) :
    ∀ a ∈ namedClasses, ∀ out,
      settleOnOwnBase core core.index res ctxBase sctxUnsat (buildSignatureSet namedClasses) hyp? params individuals
        turn a = some out →
        (out.isUnsat = true ↔
          ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
        (out.isUnsat = false →
          (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
          ∀ b, b ∈ out.allSubs.toList ↔
            b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
        (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i) := by
  intro a haMem out hm
  unfold settleOnOwnBase at hm
  cases hyp? with
  | none => simp at hm
  | some hyp =>
    dsimp only at hm
    by_cases hllS : (res.state.labelList.size != res.state.rep.size) = true
    · simp only [hllS, ↓reduceIte] at hm; simp at hm
    · have hllEq : res.state.labelList.size = res.state.rep.size := by
        simpa [bne_iff_ne] using hllS
      simp only [hllS, Bool.false_eq_true, ↓reduceIte] at hm
      generalize ownBaseCert core res (buildSignatureSet namedClasses) _ _ a = cert? at hm
      cases cert? with
      | none => simp [verifyOnOwnBase] at hm
      | some gc =>
        rcases gc with ⟨g, cert⟩
        unfold verifyOnOwnBase at hm
        dsimp only at hm
        cases hcg : coupledCertifyABoxGraft core core.index res g (some ctxBase) with
        | none => rw [hcg] at hm; simp at hm
        | some tup =>
          rcases tup with ⟨st2, crit2, ctx2⟩
          rw [hcg] at hm; dsimp only at hm
          have hcgSpec := coupledCertifyABoxGraft_spec core res g ctxBase hllEq hcg
          exact coupledSolveAndVerify_spec core namedClasses res st2 crit2 ctx2 #[] #[] st2 crit2 ctx2
            (fun _ => some cert) hfacts hclsCore hcertCore hcgSpec.1 hcgSpec.2 (fun _ h => by simp at h)
            (fun _ h => by simp at h) hcgSpec.1 #[] (fun _ h => by simp at h) a haMem out hm

private theorem withOwnBase_cases {first : Option VerifiedClassOut × WavePayload} {own : Unit → Option VerifiedClassOut}
    {rest : Unit → Option VerifiedClassOut × WavePayload} {out : VerifiedClassOut}
    (h : (withOwnBase first own rest).1 = some out) :
    first.1 = some out ∨ own () = some out ∨ (rest ()).1 = some out := by
  unfold withOwnBase at h
  rcases first with ⟨_ | o, pay⟩
  · cases ho : own () with
    | none => rw [ho] at h; exact .inr (.inr h)
    | some o => rw [ho] at h; exact .inr (.inl h)
  · exact .inl h

/-- The first turns of a class, with a base model of its own between them. -/
private theorem withOwnBase_spec {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (res : Result) (stBase : State) (critBase : Array Bool)
    (ctxBase : LocalCertCtx) (sharedModels : Array LocalGraph) (sctxUnsat : CoupledSearchCtx)
    {hyp? : Option Hypertableau.HypFallback} (params : CoupledParams) {individuals : Array Nat} {turn : Nat}
    {solve₁ solve₂ : IRI → Option CoupledClassCert}
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index stBase critBase ctxBase = true)
    (hllLt : ∀ v < res.state.rep.size, stBase.labelList.getD v #[] = res.state.labelList.getD v #[])
    (hsharedOk : ∀ g ∈ sharedModels.toList, checkLocalModel core core.index stBase critBase ctxBase g false = true)
    (satModels : Array (State × Array Bool))
    (hsatModsOk : ∀ m ∈ satModels.toList, certifySatClosedStrict core m.1 m.2 = true)
    (a : IRI) (haMem : a ∈ namedClasses) (out : VerifiedClassOut)
    (hst : (withOwnBase
      (coupledSolveAndVerifyWave core core.index res stBase critBase sharedModels #[] stBase critBase ctxBase
        (buildSignatureSet namedClasses) solve₁ true a satModels)
      (fun _ => settleOnOwnBase core core.index res ctxBase sctxUnsat (buildSignatureSet namedClasses) hyp? params
        individuals turn a)
      (fun _ => coupledSolveAndVerifyWave core core.index res stBase critBase sharedModels #[] stBase critBase ctxBase
        (buildSignatureSet namedClasses) solve₂ true a satModels)).1 = some out) :
      (out.isUnsat = true ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
      (out.isUnsat = false →
        (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
        ∀ b, b ∈ out.allSubs.toList ↔
          b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
      (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i) := by
  rcases withOwnBase_cases hst with hst | hst | hst
  · rw [coupledSolveAndVerifyWave_fst] at hst
    exact coupledSolveAndVerify_spec core namedClasses res stBase critBase ctxBase sharedModels #[]
      stBase critBase ctxBase _ hfacts hclsCore hcertCore hctx hllLt hsharedOk (fun _ h => by simp at h) hctx satModels hsatModsOk a haMem out hst
  · exact settleOnOwnBase_spec core namedClasses res ctxBase sctxUnsat _ params _ _ hfacts hclsCore hcertCore a haMem
      out hst
  · rw [coupledSolveAndVerifyWave_fst] at hst
    exact coupledSolveAndVerify_spec core namedClasses res stBase critBase ctxBase sharedModels #[]
      stBase critBase ctxBase _ hfacts hclsCore hcertCore hctx hllLt hsharedOk (fun _ h => by simp at h) hctx satModels hsatModsOk a haMem out hst

private theorem coupledTakeBaseTurns_spec {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (res : Result)
    (critBase : Array Bool) (ctxBase : LocalCertCtx) (sctxUnsat : CoupledSearchCtx) (numWorkers : Nat)
    (params : CoupledParams) (failPrems : IRI → Array Nat)
    (hyp? : Option Hypertableau.HypFallback)
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true) (solve : List Nat → IRI → Option VerifiedClassOut)
    (vf : IRI → Option VerifiedClassOut)
    (hsolve : ∀ turns, ∀ a ∈ namedClasses, ∀ out, solve turns a = some out →
        (out.isUnsat = true ↔
          ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
        (out.isUnsat = false →
          (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
          ∀ b, b ∈ out.allSubs.toList ↔
            b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
        (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i))
    (hvf : ∀ a ∈ namedClasses, ∀ out, vf a = some out →
        (out.isUnsat = true ↔
          ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
        (out.isUnsat = false →
          (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
          ∀ b, b ∈ out.allSubs.toList ↔
            b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
        (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i)) :
    ∃ vf' : IRI → Option VerifiedClassOut,
      coupledTakeBaseTurns core core.index res critBase ctxBase sctxUnsat numWorkers params
        (buildSignatureSet namedClasses) failPrems hyp? solve (namedClasses.map fun a => (a, vf a)) =
        namedClasses.map (fun a => (a, vf' a)) ∧
      (∀ a ∈ namedClasses, ∀ out, vf' a = some out →
        (out.isUnsat = true ↔
          ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
        (out.isUnsat = false →
          (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
          ∀ b, b ∈ out.allSubs.toList ↔
            b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
        (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i)) := by
  unfold coupledTakeBaseTurns
  have hfill : ∀ (turns : List Nat) (g : IRI → Option VerifiedClassOut),
      (namedClasses.map fun a => (a, g a)).map (fillMissingCert (solve turns)) =
        namedClasses.map (fun a => (a, match g a with | some out => some out | none => solve turns a)) := by
    intro turns g
    rw [List.map_map]
    apply List.map_congr_left
    intro a _; dsimp [fillMissingCert]; cases g a <;> rfl
  dsimp only
  generalize sharedTurns params res.state _ = split
  obtain ⟨vf₀, h₀, hvf₀⟩ : ∃ vf₀ : IRI → Option VerifiedClassOut,
      (if split.1.isEmpty then namedClasses.map (fun a => (a, vf a)) else
        mapParallel numWorkers (fillMissingCert (solve split.1)) (namedClasses.map fun a => (a, vf a))
          params.tasksPerWorker) = namedClasses.map (fun a => (a, vf₀ a)) ∧
      ∀ a ∈ namedClasses, ∀ out, vf₀ a = some out → vf a = some out ∨ solve split.1 a = some out := by
    split
    · exact ⟨vf, rfl, fun a _ out h => .inl h⟩
    · refine ⟨_, by rw [mapParallel_eq, hfill], fun a _ out h => ?_⟩
      cases h1 : vf a with
      | some out1 => rw [h1] at h; exact .inl h
      | none => rw [h1] at h; exact .inr h
  rw [h₀]
  obtain ⟨vf₁, h₁, hvf₁⟩ := coupledRetryAltBases_spec core namedClasses res critBase ctxBase sctxUnsat params
    _ hyp? numWorkers (shortTurns params res.state) hfacts hclsCore hcertCore 3 [] vf₀
    fun a ha out h => (hvf₀ a ha out h).elim (hvf a ha out) (hsolve _ a ha out)
  rw [h₁, mapParallel_eq, hfill]
  refine coupledRetryAltBases_spec core namedClasses res critBase ctxBase sctxUnsat params
    _ hyp? numWorkers (longTurns params res.state) hfacts hclsCore hcertCore 3 [] _ fun a ha out h => ?_
  cases h1 : vf₁ a with
  | some out1 => rw [h1] at h; exact hvf₁ a ha out (h1.trans h)
  | none => rw [h1] at h; exact hsolve _ a ha out h

private theorem filterMap_checkLocalModel_sound {p : Problem}
    (core : CoreTBox p) (st : State) (crit : Array Bool) (ctx : LocalCertCtx)
    (bs : List LocalGraph) :
    ∀ g ∈ ((bs.map fun g => if checkLocalModel core core.index st crit ctx g false then some g else none).filterMap id).toArray.toList,
      checkLocalModel core core.index st crit ctx g false = true := by
  intro g hg
  simp only [List.mem_filterMap] at hg
  obtain ⟨og, hog, heq⟩ := hg
  rw [List.mem_map] at hog
  obtain ⟨g', _, rfl⟩ := hog
  dsimp only [id] at heq
  cases hchk : checkLocalModel core core.index st crit ctx g' false with
  | false => rw [hchk] at heq; simp at heq
  | true => rw [hchk] at heq; simp only [↓reduceIte, Option.some.injEq] at heq; subst heq; exact hchk

/-- Every shared model that `coupledSharedRaw` returns passed the kernel check. -/
private theorem coupledSharedRaw_checked {p : Problem} (core : CoreTBox p) (res : Result)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx) (numWorkers : Nat)
    (params : CoupledParams) (baseSctx? : Option CoupledSearchCtx) (skipShared : Bool := false) :
    ∀ g ∈ (((coupledSharedRaw core core.index res stBase critBase ctxBase numWorkers params
        baseSctx? skipShared).2).filterMap id).toArray.toList,
      checkLocalModel core core.index stBase critBase ctxBase g false = true := by
  intro g hgMem
  unfold coupledSharedRaw at hgMem
  cases skipShared with
  | true => simp at hgMem
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, mapParallel_eq] at hgMem
  generalize coupledSearchCtxP params core core.index stBase critBase ctxBase
    (some res.state.rep.size) (some res.state.nodeOf) baseSctx? = sctxBase0 at hgMem
  cases hbi : buildHubSliceInputs core sctxBase0 with
  | some tri =>
    rcases tri with ⟨gFull, sctxSlice, sliceSeeds⟩
    rw [hbi] at hgMem; dsimp only at hgMem
    cases hchk : checkLocalModel core core.index stBase critBase ctxBase
        (packHubSlices stBase.rep.size gFull (sliceSeeds.toList.map (buildOneHubSlice core sctxSlice))) false with
    | false => rw [hchk] at hgMem; simp at hgMem
    | true =>
      rw [hchk] at hgMem
      simp only [↓reduceIte, List.filterMap_cons, id, List.filterMap_nil, List.mem_singleton] at hgMem
      subst hgMem; exact hchk
  | none =>
    rw [hbi] at hgMem; dsimp only at hgMem
    simp only [List.mem_filterMap] at hgMem
    obtain ⟨og, hogMem, hogEq⟩ := hgMem
    rw [List.mem_map] at hogMem
    obtain ⟨seed, _, rfl⟩ := hogMem
    dsimp only [id] at hogEq
    cases hbm : buildSharedLocalModel core sctxBase0 seed with
    | none => rw [hbm] at hogEq; cases hogEq
    | some g' =>
      rw [hbm] at hogEq; dsimp only at hogEq
      cases hchk : checkLocalModel core core.index stBase critBase ctxBase g' false with
      | false => rw [hchk] at hogEq; simp at hogEq
      | true =>
        rw [hchk] at hogEq; simp only [↓reduceIte, Option.some.injEq] at hogEq
        subst hogEq; exact hchk

private theorem coupledSolveWithBase_spec {SatP : Prop} {UnsatP : IRI → Prop} {SubP : IRI → IRI → Prop}
    {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (res : Result) (numWorkers : Nat) (params : CoupledParams)
    (stBase : State) (critBase : Array Bool) (ctxBase : LocalCertCtx)
    {ctxOrig? : Option LocalCertCtx} {sctxUnsat : CoupledSearchCtx} {s : SatSeedResult}
    {baseSctx? : Option CoupledSearchCtx} {skipShared : Bool}
    (satModels : Array (State × Array Bool))
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hmodels : SatP ↔ ∃ i : Interpretation datatypeMap, p.Models i)
    (hunsatEq : ∀ c ∈ namedClasses,
      UnsatP c ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes c x)
    (hsubEq : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
      SubP a b ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hctx : certLocalCertCtx core core.index stBase critBase ctxBase = true)
    (hllLt : ∀ v < res.state.rep.size,
      stBase.labelList.getD v #[] = res.state.labelList.getD v #[])
    (hsatModsOk : ∀ m ∈ satModels.toList, certifySatClosedStrict core m.1 m.2 = true)
    (hsolve : coupledSolveWithBase core core.index res
      stBase critBase ctxBase numWorkers params namedClasses (buildSignatureSet namedClasses)
      (coupledSharedRaw core core.index res
        stBase critBase ctxBase numWorkers params baseSctx? skipShared) ctxOrig? sctxUnsat satModels = some s) :
    SatSeedSpec SatP UnsatP SubP namedClasses s := by
  unfold coupledSolveWithBase at hsolve
  simp only [finishClasses_eq, mapParallel_eq, par2_eq, Observability.timed] at hsolve
  let res0 := res
  let sctxBase0 := (coupledSharedRaw core core.index res stBase critBase ctxBase numWorkers params baseSctx? skipShared).1
  let sharedRaw0 := (coupledSharedRaw core core.index res stBase critBase ctxBase numWorkers params baseSctx? skipShared).2
  have hsharedOk : ∀ g ∈ (sharedRaw0.filterMap id).toArray.toList,
      checkLocalModel core core.index stBase critBase ctxBase g false = true :=
    coupledSharedRaw_checked core res stBase critBase ctxBase numWorkers params baseSctx? skipShared
  generalize hsmDef : (sharedRaw0.filterMap id).toArray = sharedModels at hsolve hsharedOk
  generalize hckpDef : harvestCKP core core.index res stBase critBase sharedModels (buildSignatureSet namedClasses) #[] satModels = ckp0 at hsolve
  cases hstack : stackSharedModel? core core.index stBase critBase ctxBase sharedModels
      (namedClasses.countP fun a => !isSettledClass core core.index res stBase critBase ckp0 a) with
  | some tup =>
    rcases tup with ⟨stSat, critSat, ctxSat⟩
    simp only [hstack] at hsolve
    cases hcs : certLocalCertCtx core core.index stSat critSat ctxSat with
    | true =>
      simp only [hcs, ↓reduceIte] at hsolve
      have hsatSharedOk : ∀ g ∈ ((if ckp0.totalOpenPoss > 2048 then
          (packCleanRootBatches
            (((Id.run do
                let mut out : Array Nat := #[]
                for a in namedClasses do
                  if !isSettledClass core core.index res stBase critBase ckp0 a then
                    if let some idxA := core.table.lookup (.lit a true) then
                      out := out.push idxA
                return out.toList).map (buildOneCleanRoot core
                  (coupledSearchCtxP params core core.index stSat critSat ctxSat
                    (some res.state.rep.size) (some res.state.nodeOf) (some sctxBase0))
                  (buildPseudoModelIdx core
                    (coupledSearchCtxP params core core.index stSat critSat ctxSat
                      (some res.state.rep.size) (some res.state.nodeOf) (some sctxBase0))))).filterMap id).toArray 16).map
            fun g => if checkLocalModel core core.index stSat critSat ctxSat g false then some g else none
          else []).filterMap id).toArray.toList,
          checkLocalModel core core.index stSat critSat ctxSat g false = true := by
        split
        · exact filterMap_checkLocalModel_sound core stSat critSat ctxSat _
        · intro _ h; simp at h
      exact coupledFinalize_spec core namedClasses stBase critBase ctxBase _
        hmodels hunsatEq hsubEq hcertCore hctx
        (fun a haMem out hout =>
          runCKPWaves_sound (P := fun (a : IRI) (out : VerifiedClassOut) =>
              a ∈ namedClasses →
              (out.isUnsat = true ↔
                ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
              (out.isUnsat = false →
                (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
                ∀ b, b ∈ out.allSubs.toList ↔
                  b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
              (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i))
            numWorkers params.tasksPerWorker _ _
            (fun pc a out hst haMem => by
              rw [coupledSolveAndVerifyWithFallbackWave_fst] at hst
              exact coupledSolveAndVerifyWithFallback_spec core namedClasses res stBase critBase ctxBase sharedModels _
                stSat critSat ctxSat _ _ hfacts hclsCore hcertCore hctx hllLt hsharedOk hsatSharedOk hcs satModels hsatModsOk a haMem out hst)
            _ ({} : ProofCache) ({} : Std.HashMap IRI VerifiedClassOut) (fun _ _ h => by simp at h) a out hout haMem)
        hsolve
    | false =>
      simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hsolve
      cases ctxOrig? with
      | some _ =>
        exact coupledFinalize_spec core namedClasses stBase critBase ctxBase _
          hmodels hunsatEq hsubEq hcertCore hctx
          (fun a haMem out hout =>
            runCKPWaves_sound (P := fun (a : IRI) (out : VerifiedClassOut) =>
                a ∈ namedClasses →
                (out.isUnsat = true ↔
                  ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
                (out.isUnsat = false →
                  (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
                  ∀ b, b ∈ out.allSubs.toList ↔
                    b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
                (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i))
              numWorkers params.tasksPerWorker _ _
              (fun pc a out hst haMem => by
                rw [coupledSolveAndVerifyWave_fst] at hst
                exact coupledSolveAndVerify_spec core namedClasses res stBase critBase ctxBase sharedModels #[]
                  stBase critBase ctxBase _ hfacts hclsCore hcertCore hctx hllLt hsharedOk (fun _ h => by simp at h) hctx satModels hsatModsOk a haMem out hst)
              _ ({} : ProofCache) ({} : Std.HashMap IRI VerifiedClassOut) (fun _ _ h => by simp at h) a out hout haMem)
          hsolve
      | none =>
        dsimp only at hsolve
        obtain ⟨vf', hEq, hvf'⟩ := coupledTakeBaseTurns_spec core namedClasses res critBase ctxBase sctxUnsat numWorkers params
          (findAltBasePremises core params res stBase critBase (buildBaseModelIndex core core.index res stBase critBase)
            sharedModels (buildSharedModelIndex core sharedModels) sctxBase0 sctxUnsat (buildSignatureSet namedClasses))
          (some (Hypertableau.HypFallback.init core core.index))
          hfacts hclsCore hcertCore _ _
          (fun _ a haMem out hout => (Option.or_eq_some_iff.mp hout).elim
            (settleOnOwnBase_spec core namedClasses res ctxBase sctxUnsat _ params _ _ hfacts hclsCore hcertCore a haMem out)
            fun h => coupledSolveAndVerify_spec core namedClasses res stBase critBase ctxBase sharedModels #[]
              stBase critBase ctxBase _ hfacts hclsCore hcertCore hctx hllLt hsharedOk (fun _ h => by simp at h) hctx satModels hsatModsOk a haMem out h.2)
          (fun a haMem out hout =>
            runCKPWaves_sound (P := fun (a : IRI) (out : VerifiedClassOut) =>
                a ∈ namedClasses →
                (out.isUnsat = true ↔
                  ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
                (out.isUnsat = false →
                  (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
                  ∀ b, b ∈ out.allSubs.toList ↔
                    b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
                (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i))
              numWorkers params.tasksPerWorker _ _
              (fun _ a out hst haMem =>
                withOwnBase_spec core namedClasses res stBase critBase ctxBase sharedModels sctxUnsat params hfacts
                  hclsCore hcertCore hctx hllLt hsharedOk satModels hsatModsOk a haMem out hst)
              _ ({} : ProofCache) ({} : Std.HashMap IRI VerifiedClassOut) (fun _ _ h => by simp at h) a out hout haMem)
        rw [hEq] at hsolve
        exact coupledFinalize_spec core namedClasses stBase critBase ctxBase vf'
          hmodels hunsatEq hsubEq hcertCore hctx hvf' hsolve
  | none =>
    simp only [hstack] at hsolve
    cases ctxOrig? with
    | some _ =>
      exact coupledFinalize_spec core namedClasses stBase critBase ctxBase _
        hmodels hunsatEq hsubEq hcertCore hctx
        (fun a haMem out hout =>
          runCKPWaves_sound (P := fun (a : IRI) (out : VerifiedClassOut) =>
              a ∈ namedClasses →
              (out.isUnsat = true ↔
                ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
              (out.isUnsat = false →
                (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
                ∀ b, b ∈ out.allSubs.toList ↔
                  b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
              (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i))
            numWorkers params.tasksPerWorker _ _
            (fun pc a out hst haMem => by
              rw [coupledSolveAndVerifyWave_fst] at hst
              exact coupledSolveAndVerify_spec core namedClasses res stBase critBase ctxBase sharedModels #[]
                stBase critBase ctxBase _ hfacts hclsCore hcertCore hctx hllLt hsharedOk (fun _ h => by simp at h) hctx satModels hsatModsOk a haMem out hst)
            _ ({} : ProofCache) ({} : Std.HashMap IRI VerifiedClassOut) (fun _ _ h => by simp at h) a out hout haMem)
        hsolve
    | none =>
      dsimp only at hsolve
      obtain ⟨vf', hEq, hvf'⟩ := coupledTakeBaseTurns_spec core namedClasses res critBase ctxBase sctxUnsat numWorkers params
        (findAltBasePremises core params res stBase critBase (buildBaseModelIndex core core.index res stBase critBase)
          sharedModels (buildSharedModelIndex core sharedModels) sctxBase0 sctxUnsat (buildSignatureSet namedClasses))
        (some (Hypertableau.HypFallback.init core core.index))
        hfacts hclsCore hcertCore _ _
        (fun _ a haMem out hout => (Option.or_eq_some_iff.mp hout).elim
          (settleOnOwnBase_spec core namedClasses res ctxBase sctxUnsat _ params _ _ hfacts hclsCore hcertCore a haMem out)
          fun h => coupledSolveAndVerify_spec core namedClasses res stBase critBase ctxBase sharedModels #[]
            stBase critBase ctxBase _ hfacts hclsCore hcertCore hctx hllLt hsharedOk (fun _ h => by simp at h) hctx satModels hsatModsOk a haMem out h.2)
        (fun a haMem out hout =>
          runCKPWaves_sound (P := fun (a : IRI) (out : VerifiedClassOut) =>
              a ∈ namedClasses →
              (out.isUnsat = true ↔
                ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) ∧
              (out.isUnsat = false →
                (∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, i.classes a x) ∧
                ∀ b, b ∈ out.allSubs.toList ↔
                  b ∈ namedClasses ∧ ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) ∧
              (out.isCritSat = true → ∃ i : Interpretation datatypeMap, p.Models i))
            numWorkers params.tasksPerWorker _ _
            (fun _ a out hst haMem =>
              withOwnBase_spec core namedClasses res stBase critBase ctxBase sharedModels sctxUnsat params hfacts
                hclsCore hcertCore hctx hllLt hsharedOk satModels hsatModsOk a haMem out hst)
            _ ({} : ProofCache) ({} : Std.HashMap IRI VerifiedClassOut) (fun _ _ h => by simp at h) a out hout haMem)
      rw [hEq] at hsolve
      exact coupledFinalize_spec core namedClasses stBase critBase ctxBase vf'
        hmodels hunsatEq hsubEq hcertCore hctx hvf' hsolve

private theorem coupledResolveCritABox_spec {SatP : Prop} {UnsatP : IRI → Prop} {SubP : IRI → IRI → Prop}
    {p : Problem}
    (core : CoreTBox p) (namedClasses : List IRI) (res : Result) (numWorkers : Nat) (params : CoupledParams)
    {ctx0? : Option LocalCertCtx} {s : SatSeedResult}
    (hfacts : ∀ i : Interpretation datatypeMap, p.Models i → SatCheck.SatFactsSound core res.state i)
    (hmodels : SatP ↔ ∃ i : Interpretation datatypeMap, p.Models i)
    (hunsatEq : ∀ c ∈ namedClasses,
      UnsatP c ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes c x)
    (hsubEq : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
      SubP a b ↔
        ∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x)
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcertCore : certifyCoreProblem core = true)
    (hres : coupledResolveCritABox core core.index res
      (aboxSeeds p) numWorkers params namedClasses (buildSignatureSet namedClasses) ctx0? = some s) :
    SatSeedSpec SatP UnsatP SubP namedClasses s := by
  unfold coupledResolveCritABox at hres
  have hgraft : ∀ g baseCtx? tup, res.state.labelList.size = res.state.rep.size →
      coupledCertifyABoxGraft core core.index res g baseCtx? = some tup →
      certLocalCertCtx core core.index tup.1 tup.2.1 tup.2.2 = true ∧
      ∀ v < res.state.rep.size, tup.1.labelList.getD v #[] = res.state.labelList.getD v #[] := by
    intro g baseCtx? tup hllS hEq
    rw [coupledCertifyABoxGraft_eq] at hEq
    dsimp only at hEq
    cases hchk : certLocalCertCtx core core.index
        (graftStateWithNodeOf res.state res.critical g).1
        (graftStateWithNodeOf res.state res.critical g).2
        (buildLocalCertCtx core core.index
          (graftStateWithNodeOf res.state res.critical g).1
          (graftStateWithNodeOf res.state res.critical g).2 baseCtx?) with
    | false => rw [hchk] at hEq; simp at hEq
    | true =>
      rw [hchk] at hEq; simp only [↓reduceIte, Option.some.injEq] at hEq
      subst hEq
      exact ⟨hchk, fun v hv => graftStateWithNodeOf_labelList_lt res.state res.critical g hllS hv⟩
  have hseedsSpec : ∀ maxWork? ctx0 sctx0 tup,
      (coupledCritABoxSeeds maxWork? core core.index res numWorkers params ctx0 sctx0).1 = some tup →
      certLocalCertCtx core core.index tup.1 tup.2.1 tup.2.2 = true ∧
      ∀ v < res.state.rep.size, tup.1.labelList.getD v #[] = res.state.labelList.getD v #[] := by
    intro maxWork? ctx0 sctx0 tup hEq
    unfold coupledCritABoxSeeds at hEq
    simp only [mapParallel_eq, Observability.timed] at hEq
    cases hsz : (res.state.labels.size == res.state.rep.size &&
        res.state.labelList.size == res.state.rep.size) with
    | false => rw [hsz] at hEq; simp at hEq
    | true =>
      rw [hsz] at hEq; simp only [↓reduceIte] at hEq
      have hllS : res.state.labelList.size = res.state.rep.size :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp hsz).2
      obtain ⟨_, _, hid⟩ := List.exists_of_findSome?_eq_some hEq
      obtain ⟨g, _, hg⟩ := Option.bind_eq_some_iff.mp hid
      split at hg
      · exact hgraft g _ _ hllS hg
      · cases hg
  have hsearchSpec : ∀ ctx0 g tup, coupledCritABoxGraft core core.index res ctx0 g = some tup →
      certLocalCertCtx core core.index tup.1 tup.2.1 tup.2.2 = true ∧
      ∀ v < res.state.rep.size, tup.1.labelList.getD v #[] = res.state.labelList.getD v #[] := by
    intro ctx0 g tup hEq
    unfold coupledCritABoxGraft at hEq
    simp only [Observability.timed] at hEq
    cases hsz : (res.state.labels.size == res.state.rep.size &&
        res.state.labelList.size == res.state.rep.size) with
    | false => rw [hsz] at hEq; simp at hEq
    | true =>
      rw [hsz] at hEq; simp only [↓reduceIte] at hEq
      exact hgraft g _ _ (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hsz).2) hEq
  have hbaseSpec : ∀ ctx0 sctx0 tup, coupledCritABoxBase core core.index res numWorkers params ctx0 sctx0 = some tup →
      certLocalCertCtx core core.index tup.1 tup.2.1 tup.2.2 = true ∧
      ∀ v < res.state.rep.size, tup.1.labelList.getD v #[] = res.state.labelList.getD v #[] := by
    intro ctx0 sctx0 tup hEq
    unfold coupledCritABoxBase Observability.withTask at hEq
    simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at hEq
    rcases hEq with h | ⟨_, h | ⟨_, h⟩⟩
    · exact hseedsSpec _ _ _ _ h
    · obtain ⟨g, _, hg⟩ := Option.bind_eq_some_iff.mp h
      exact hsearchSpec _ g _ hg
    · split at h
      · exact hseedsSpec _ _ _ _ h
      · cases h
  have hmkIncon : ∀ iri jInd pf,
      (if core.table.lookup (.nom (.named iri) true) == some jInd &&
          checkIntRefuteRoot core core.index res.state #[jInd] pf then
        some { pureHierarchy? := some {
          consistent := false
          classes := namedClasses
          unsatisfiable := namedClasses
          pairs := []
          equivalences := []
          directParents := []
        } }
      else none) = some s →
      SatSeedSpec SatP UnsatP SubP namedClasses s := by
    intro iri jInd pf hEq
    cases hchk : (core.table.lookup (.nom (.named iri) true) == some jInd &&
        checkIntRefuteRoot core core.index res.state #[jInd] pf) with
    | false => rw [hchk] at hEq; simp at hEq
    | true =>
      rw [hchk] at hEq; simp only [↓reduceIte, Option.some.injEq] at hEq
      subst hEq
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      apply satSeedSpec_of_pure
      refine ⟨fun _ => ?_, fun hc => by cases hc⟩
      rw [hmodels]
      exact coupledCheckIntRefute_ind_unsat core res.state hfacts hchk.1 hchk.2
  dsimp only [Observability.timed] at hres
  split at hres
  next h0 hpr =>
    simp only [Option.some.injEq] at hres; subst hres
    obtain ⟨⟨iri, jInd, pf⟩, _, hmk⟩ := Option.bind_eq_some_iff.mp hpr
    exact hmkIncon iri jInd pf hmk
  next =>
    generalize hctx0Def : ctxOrBuild core core.index res ctx0? = ctx0 at hres
    cases hs : coupledCritABoxBase core core.index res numWorkers params ctx0 (coupledSearchCtxP params core core.index res.state res.critical ctx0) with
    | some tup =>
      rcases tup with ⟨st1, crit1, ctx1⟩
      rw [hs] at hres; dsimp only [Observability.timed] at hres
      obtain ⟨hctx1, hll1⟩ := hbaseSpec _ _ (st1, crit1, ctx1) hs
      exact coupledSolveWithBase_spec core namedClasses res numWorkers _ st1 crit1 ctx1 #[]
        hfacts hmodels hunsatEq hsubEq hclsCore hcertCore hctx1 hll1 (fun _ h => by simp at h) hres
    | none =>
      rw [hs] at hres; dsimp only at hres
      obtain ⟨⟨iri, jInd, pf⟩, _, hmk⟩ := Option.bind_eq_some_iff.mp hres
      exact hmkIncon iri jInd pf hmk

/-- End-to-end kernel soundness and completeness of `classifyCoupledProblem` under `datatypeMap`. -/
private theorem classifyCoupledProblem_sound_complete {p0 : Problem} {namedClasses : List IRI}
    {numWorkers : Nat} {params : CoupledParams} {s : SatSeedResult}
    (hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false)
    (hcls : classifyCoupledProblem p0 namedClasses numWorkers params = some s) :
    SatSeedSpec
      (∃ i : Interpretation datatypeMap, p0.Models i)
      (fun c => ∀ i : Interpretation datatypeMap, p0.Models i → ∀ x, ¬ i.classes c x)
      (fun a b => ∀ i : Interpretation datatypeMap, p0.Models i → ∀ x, i.classes a x → i.classes b x)
      namedClasses s := by
  unfold classifyCoupledProblem at hcls
  simp -zeta only [Observability.timed_eq, Observability.emit_eq, Observability.leaveAllocated_eq, par2IfSeq_eq,
    overlapCheck_eq] at hcls
  dsimp only at hcls
  have hmodels : (∃ i : Interpretation datatypeMap, p0.Models i) ↔
      ∃ i : Interpretation datatypeMap, (coupledNormalizeData p0).Models i :=
    (coupledNormalizeData_models_iff p0).symm
  have hunsatEq : ∀ c ∈ namedClasses,
      (∀ i : Interpretation datatypeMap, p0.Models i → ∀ x, ¬ i.classes c x) ↔
        ∀ i : Interpretation datatypeMap, (coupledNormalizeData p0).Models i → ∀ x, ¬ i.classes c x :=
    fun c _ => (coupledNormalizeData_entails_unsat_iff p0 c).symm
  have hsubEq : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
      (∀ i : Interpretation datatypeMap, p0.Models i → ∀ x, i.classes a x → i.classes b x) ↔
        ∀ i : Interpretation datatypeMap, (coupledNormalizeData p0).Models i → ∀ x, i.classes a x → i.classes b x :=
    fun a _ b _ => (coupledNormalizeData_entails_subClass_iff p0 a b).symm
  generalize hpDef : coupledNormalizeData p0 = p at hcls hmodels hunsatEq hsubEq
  generalize hcoreDef : CoreTBox.build p (coupledCoreSeeds p namedClasses (aboxSeeds p)) = core at hcls
  generalize hautoDef : (if p.chains.isEmpty then none else buildCertifiedRoleAuto core core.index) = auto? at hcls
  have hautoSound : ∀ auto, auto? = some auto → RoleAutoSound core auto := fun auto h =>
    auto?_sound core auto (hautoDef.trans h)
  generalize hresDef : runWithABoxLogged core namedClasses (aboxSeeds p) auto? = runOut at hcls
  rcases runOut with ⟨namedArr, res, aboxStatus, log⟩
  dsimp only at hcls
  cases hsat : res.state.saturated with
  | false => simp [hsat] at hcls
  | true =>
  simp only [hsat, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcls
  cases hinc : (aboxStatus.inconsistent &&
      SatCheck.checkABoxInconsistent core (SatCheck.checkSatLog core auto? log) (aboxSeeds p)) with
  | true =>
    simp only [hinc, ↓reduceIte, Option.some.injEq] at hcls
    subst hcls
    obtain ⟨_, hincChk⟩ := Bool.and_eq_true_iff.mp hinc
    apply satSeedSpec_of_pure
    refine ⟨fun _ => ?_, fun hc => by cases hc⟩
    rw [hmodels]
    rintro ⟨i, hm⟩
    exact SatCheck.checkABoxInconsistent_sound hm
      (SatCheck.checkSatLog_sound core i hm hautoSound log) hincChk
  | false =>
    simp only [hinc, Bool.false_eq_true, ↓reduceIte] at hcls
    cases hmatch : SatCheck.checkSatStateMatches res.state (SatCheck.checkSatLog core auto? log) with
    | false => simp [hmatch] at hcls
    | true =>
      simp only [hmatch, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcls
      have hfacts : ∀ i : Interpretation datatypeMap, p.Models i →
          SatCheck.SatFactsSound core res.state i := fun i hm =>
        SatCheck.checkSatStateMatches_sound
          (SatCheck.checkSatLog_sound core i hm hautoSound log) hmatch
      cases hcertCore : certifyCoreProblem core with
            | false => simp [hcertCore] at hcls
            | true =>
              simp only [hcertCore, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcls
              cases hallSat : namedClasses.all (classDecided core res) with
              | true =>
                -- Pure saturation fast path (or critical-ABox fallback)
                simp only [hallSat, ↓reduceIte] at hcls
                cases hfast : (!hasCriticalABox core res (aboxSeeds p) &&
                    certifySatClosedStrict core res.state res.critical && coupledHasActiveNode res) with
                | false =>
                  simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hcls
                  exact coupledResolveCritABox_spec core namedClasses res numWorkers params hfacts hmodels hunsatEq hsubEq hclsCore hcertCore hcls
                | true =>
                  simp only [hfast, ↓reduceIte, Option.some.injEq] at hcls
                  subst hcls
                  obtain ⟨hfast1, hactAny⟩ := Bool.and_eq_true_iff.mp hfast
                  obtain ⟨_, hcertClosed⟩ := Bool.and_eq_true_iff.mp hfast1
                  have hsatO : ∃ i : Interpretation datatypeMap, p0.Models i := by
                    rw [hmodels]
                    unfold coupledHasActiveNode coupledHasActiveNodeState at hactAny
                    obtain ⟨v, hvRange, hvAct⟩ := List.any_eq_true.mp hactAny
                    have hvLt : v < res.state.rep.size := List.mem_range.mp hvRange
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvAct
                    have hact : ActiveNode res.state res.critical v := ⟨hvLt, hvAct.2, hvAct.1⟩
                    exact certified_sat_of_active core res hcertCore hcertClosed hact
                  have hdecAt : ∀ a ∈ namedClasses,
                      ∃ idx v cl cr, classStatusAt core res a = some (idx, v, cl, cr) ∧
                        core.table.lookup (.lit a true) = some idx ∧
                        res.state.nodeOf[idx]? = some v ∧
                        v < res.state.rep.size ∧
                        cl = res.state.clashed.getD v false ∧
                        cr = res.critical.getD v false ∧
                        (cl = true ∨ cr = false) := by
                    intro a ha
                    have h1 := List.all_eq_true.mp hallSat a ha
                    unfold classDecided at h1
                    cases hcs : classStatusAt core res a with
                    | none => rw [hcs] at h1; cases h1
                    | some tup =>
                      rcases tup with ⟨idx, v, cl, cr⟩
                      rw [hcs] at h1
                      unfold classStatusAt at hcs
                      cases hlk : core.table.lookup (.lit a true) with
                      | none => simp [hlk] at hcs
                      | some idx' =>
                        simp only [hlk] at hcs
                        cases hno : res.state.nodeOf[idx']? with
                        | none => simp [hno] at hcs
                        | some v' =>
                          simp only [hno] at hcs
                          split at hcs
                          · rename_i hvlt
                            simp only [Option.some.injEq, Prod.mk.injEq] at hcs
                            obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs
                            simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
                            exact ⟨idx', v', _, _, rfl, rfl, hno, hvlt, rfl, rfl, h1⟩
                          · cases hcs
                  have hunsatIff : ∀ a ∈ namedClasses,
                      (satClashed core res a = true) ↔
                      ∀ i : Interpretation datatypeMap, p0.Models i → ∀ x, ¬ i.classes a x := by
                    intro a ha
                    obtain ⟨idx, v, cl, cr, hcs, hlk, hno, hvlt, hclEq, hcrEq, hor⟩ := hdecAt a ha
                    unfold satClashed
                    rw [hcs, hunsatEq a ha]
                    constructor
                    · intro hclT i hm x hx
                      exact satFacts_clashed_unsat core i res.state (hfacts i hm) hlk hno hvlt
                        (hclEq ▸ hclT) x hx
                    · intro hunsat
                      cases hclB : cl with
                      | true => rfl
                      | false =>
                        have hcrF : cr = false := hor.resolve_left (by simp [hclB])
                        have hact : ActiveNode res.state res.critical v :=
                          ⟨hvlt, hcrEq ▸ hcrF, hclEq ▸ hclB⟩
                        obtain ⟨i, hm, x, hx⟩ :=
                          certified_noncritical_sat core res hcertCore hcertClosed hlk hno hact
                        exact False.elim (hunsat i hm x hx)
                  apply satSeedSpec_of_pure
                  refine ⟨fun hc => Bool.noConfusion hc, fun _ => ⟨hsatO, ?_, ?_⟩⟩
                  · intro c
                    simp only [buildHierarchy, List.mem_filter]
                    exact ⟨fun ⟨hc, hcl⟩ => ⟨hc, (hunsatIff c hc).mp hcl⟩,
                           fun ⟨hc, he⟩ => ⟨hc, (hunsatIff c hc).mpr he⟩⟩
                  · intro a b
                    simp only [mem_buildHierarchy]
                    constructor
                    · rintro ⟨a', ha'Mem, hab⟩
                      by_cases hcl : satClashed core res a' = true
                      · simp only [hcl, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
                        obtain ⟨b', hb'Mem, haEq, hbEq⟩ := hab
                        subst haEq hbEq
                        refine ⟨ha'Mem, hb'Mem, ?_⟩
                        have hunsatA := (hunsatIff a' ha'Mem).mp hcl
                        intro i hi x hx
                        exact False.elim (hunsatA i hi x hx)
                      · have hclF : satClashed core res a' = false := Bool.eq_false_iff.mpr hcl
                        simp only [hclF, Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hab
                        obtain ⟨b', hb'Sub, haEq, hbEq⟩ := hab
                        subst haEq hbEq
                        obtain ⟨haCore, haPre⟩ := hclsCore a' ha'Mem
                        obtain ⟨idx, v, cl, cr, hcs, hlk, hno, hvlt, hclEq, hcrEq, hor⟩ := hdecAt a' ha'Mem
                        rw [hcs] at hb'Sub
                        have hsigB := subsumers_mem_signature core res (buildSignatureSet namedClasses) idx hb'Sub
                        have hbMem := (mem_coupledBuildSigSet namedClasses b').mp hsigB
                        refine ⟨ha'Mem, hbMem, ?_⟩
                        rw [hsubEq a' ha'Mem b' hbMem]
                        intro i hm x hx
                        exact satFacts_subsumers_sound core i res
                          (buildSignatureSet namedClasses) (hfacts i hm) hlk hb'Sub x hx
                    · rintro ⟨haMem, hbMem, hent⟩
                      refine ⟨a, haMem, ?_⟩
                      by_cases hcl : satClashed core res a = true
                      · simp only [hcl, ↓reduceIte, List.mem_map]; exact ⟨b, hbMem, rfl⟩
                      · have hclF0 : satClashed core res a = false := Bool.eq_false_iff.mpr hcl
                        simp only [hclF0, Bool.false_eq_true, ↓reduceIte, List.mem_map]
                        obtain ⟨hbCore, _⟩ := hclsCore b hbMem
                        obtain ⟨idx, v, cl, cr, hcs, hlk, hno, hvlt, hclEq, hcrEq, hor⟩ := hdecAt a haMem
                        unfold satClashed at hclF0
                        rw [hcs] at hclF0 ⊢
                        have hcrF : cr = false := hor.resolve_left (by simp [hclF0])
                        have hact : ActiveNode res.state res.critical v :=
                          ⟨hvlt, hcrEq ▸ hcrF, hclEq ▸ hclF0⟩
                        have hentP : ∀ i : Interpretation datatypeMap, p.Models i →
                            ∀ x, i.classes a x → i.classes b x := (hsubEq a haMem b hbMem).mp hent
                        have hsigB := (mem_coupledBuildSigSet namedClasses b).mpr hbMem
                        have hsub := (certified_noncritical_subsumers_iff core res
                          (buildSignatureSet namedClasses) hfacts hcertCore hcertClosed hlk hno hact
                          hbCore hsigB).mpr hentP
                        exact ⟨b, hsub, rfl⟩
              | false =>
                -- Saturation-coupled parallel tableau path (with critical-ABox support)
                simp only [hallSat, Bool.false_eq_true, ↓reduceIte] at hcls
                have hsatModsOk : ∀ m ∈ (buildCertifiedSatModels core core.index res
                    (hasCriticalABox core res (aboxSeeds p)) auto? (buildSignatureSet namedClasses)).toList,
                    certifySatClosedStrict core m.1 m.2 = true := by
                  intro m hm
                  unfold buildCertifiedSatModels at hm
                  split at hm
                  · simp only [Observability.timed_eq, Array.toList_filter, List.mem_filter] at hm
                    exact hm.2
                  · simp at hm
                generalize hsmDef : buildCertifiedSatModels core core.index res
                    (hasCriticalABox core res (aboxSeeds p)) auto? (buildSignatureSet namedClasses) = satModels
                    at hcls hsatModsOk
                generalize hcritL : (if p.chains.isEmpty || auto?.isNone then res.critical
                  else (statusWithPaths core core.index { auto? } res.state false).critical) = critLocal at hcls
                generalize hctxDef : buildLocalCertCtx core core.index res.state critLocal = ctx at hcls
                simp only [par2_eq] at hcls
                cases hctx : certLocalCertCtx core core.index res.state critLocal ctx with
                | false =>
                  simp only [hctx, Bool.false_eq_true, ↓reduceIte] at hcls
                  exact coupledResolveCritABox_spec core namedClasses res numWorkers params hfacts hmodels hunsatEq hsubEq hclsCore hcertCore hcls
                | true =>
                  simp only [hctx, ↓reduceIte] at hcls
                  exact coupledSolveWithBase_spec core namedClasses res numWorkers params
                    res.state critLocal ctx satModels
                    hfacts hmodels hunsatEq hsubEq hclsCore hcertCore hctx (fun _ _ => rfl) hsatModsOk hcls

theorem classifyCoupledModule_sound {o : Ontology} {namedClasses : List IRI} {numWorkers : Nat}
    {params : CoupledParams} {useBinaryAbsorption : Bool} {useNominalAbsorption : Bool} {s : SatSeedResult}
    (hcls : classifyCoupledModule o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption = some s) :
    SatSeedSound o namedClasses s ∧
    ∀ h, s.pureHierarchy? = some h →
      (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
      (h.consistent = true →
        Satisfiable datatypeMap o ∧
        (∀ c, c ∈ h.unsatisfiable ↔
          c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
        (∀ a b, (a, b) ∈ h.subsumptions ↔
          a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  unfold classifyCoupledModule at hcls
  simp -zeta only [Observability.timed_eq] at hcls
  cases hallCore : namedClasses.all (fun c => isCoreClassIRI c && !usesAbsorbPrefix c) with
  | false => simp [hallCore] at hcls
  | true =>
    simp only [hallCore, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcls
    have hclsCore : ∀ c ∈ namedClasses, isCoreClassIRI c = true ∧ usesAbsorbPrefix c = false := by
      intro c hc
      have h1 := List.all_eq_true.mp hallCore c hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1
    have hnomSat : Satisfiable datatypeMap
        (if useNominalAbsorption = true then nominalAbsorb (absorbOntologySat o) else absorbOntologySat o) ↔
        Satisfiable datatypeMap (absorbOntologySat o) := by
      split
      · exact nominalAbsorb_sat_iff (absorbOntologySat o)
      · exact Iff.rfl
    have hnomUnsat : ∀ c ∈ namedClasses,
        Entails datatypeMap
          (if useNominalAbsorption = true then nominalAbsorb (absorbOntologySat o) else absorbOntologySat o)
          [.subClassOf (.named c) (.named nothing)] ↔
        Entails datatypeMap (absorbOntologySat o) [.subClassOf (.named c) (.named nothing)] := by
      intro c _
      split
      · exact nominalAbsorb_entails_iff (absorbOntologySat o) _
      · exact Iff.rfl
    have hnomSub : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
        Entails datatypeMap
          (if useNominalAbsorption = true then nominalAbsorb (absorbOntologySat o) else absorbOntologySat o)
          [.subClassOf (.named a) (.named b)] ↔
        Entails datatypeMap (absorbOntologySat o) [.subClassOf (.named a) (.named b)] := by
      intro a _ b _
      split
      · exact nominalAbsorb_entails_iff (absorbOntologySat o) _
      · exact Iff.rfl
    generalize (if useNominalAbsorption = true then nominalAbsorb (absorbOntologySat o) else absorbOntologySat o) = nomAbs
      at hcls hnomSat hnomUnsat hnomSub
    have hbinSat : Satisfiable datatypeMap
        (if (useBinaryAbsorption && !namedClasses.any usesBinAbsorbPrefix) = true then
          binaryAbsorb nomAbs
        else nomAbs) ↔ Satisfiable datatypeMap (absorbOntologySat o) := by
      rw [← hnomSat]
      split
      · exact binaryAbsorb_sat_iff nomAbs
      · exact Iff.rfl
    have hbinUnsat : ∀ c ∈ namedClasses,
        Entails datatypeMap
          (if (useBinaryAbsorption && !namedClasses.any usesBinAbsorbPrefix) = true then
            binaryAbsorb nomAbs
          else nomAbs) [.subClassOf (.named c) (.named nothing)] ↔
        Entails datatypeMap (absorbOntologySat o) [.subClassOf (.named c) (.named nothing)] := by
      intro c hc
      rw [← hnomUnsat c hc]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hcond
        exact binaryAbsorb_entails_unsat_iff (Bool.eq_false_iff.mpr (hcond.2 c hc))
      · exact Iff.rfl
    have hbinSub : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
        Entails datatypeMap
          (if (useBinaryAbsorption && !namedClasses.any usesBinAbsorbPrefix) = true then
            binaryAbsorb nomAbs
          else nomAbs) [.subClassOf (.named a) (.named b)] ↔
        Entails datatypeMap (absorbOntologySat o) [.subClassOf (.named a) (.named b)] := by
      intro a ha b hb
      rw [← hnomSub a ha b hb]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hcond
        exact binaryAbsorb_entails_subClass_iff
          (Bool.eq_false_iff.mpr (hcond.2 a ha)) (Bool.eq_false_iff.mpr (hcond.2 b hb))
      · exact Iff.rfl
    generalize (if (useBinaryAbsorption && !namedClasses.any usesBinAbsorbPrefix) = true then
        binaryAbsorb nomAbs
      else nomAbs) = binAbs at hcls hbinSat hbinUnsat hbinSub
    cases hnorm : normalizeWithDefs binAbs with
    | none => simp [hnorm] at hcls
    | some dp =>
      rcases dp with ⟨defs, pRaw⟩
      simp only [hnorm] at hcls
      generalize hp0 : guardTopInclusions (tightenOwlRealRanges pRaw) = p0 at hcls
      have htight : ∀ i : Interpretation datatypeMap, pRaw.Models i ↔ p0.Models i :=
        fun i => hp0 ▸ (tightenOwlRealRanges_models_iff pRaw).trans
          (guardTopInclusions_models_iff _)
      have hmodels0 : Satisfiable datatypeMap o ↔ ∃ i : Interpretation datatypeMap, p0.Models i := by
        rw [← absorbOntologySat_sat_iff o, ← hbinSat,
            normalizeWithDefs_sat_iff hnorm, problem_sat_iff_models]
        exact exists_congr htight
      have hunsatEq0 : ∀ c ∈ namedClasses,
          Entails datatypeMap o [.subClassOf (.named c) (.named nothing)] ↔
            ∀ i : Interpretation datatypeMap, p0.Models i → ∀ x, ¬ i.classes c x := by
        intro c hc
        obtain ⟨hcCore, hcPre⟩ := hclsCore c hc
        rw [← absorbOntologySat_entails_unsat_iff hcPre, ← hbinUnsat c hc,
            coupled_normalizeWithDefs_entails_unsat_iff hnorm hcCore]
        exact forall_congr' fun i => imp_congr (htight i) Iff.rfl
      have hsubEq0 : ∀ a ∈ namedClasses, ∀ b ∈ namedClasses,
          Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
            ∀ i : Interpretation datatypeMap, p0.Models i → ∀ x, i.classes a x → i.classes b x := by
        intro a ha b hb
        obtain ⟨haCore, haPre⟩ := hclsCore a ha
        obtain ⟨hbCore, hbPre⟩ := hclsCore b hb
        rw [← absorbOntologySat_entails_subClass_iff haPre hbPre, ← hbinSub a ha b hb,
            coupled_normalizeWithDefs_entails_subClass_iff hnorm haCore hbCore]
        exact forall_congr' fun i => imp_congr (htight i) Iff.rfl
      cases hcust : problemHasCustomData p0 with
      | false =>
        simp only [hcust, Bool.false_eq_true, ↓reduceIte] at hcls
        obtain ⟨⟨hcl, hks, hcert⟩, hpure⟩ := classifyCoupledProblem_sound_complete hclsCore hcls
        refine ⟨⟨fun a ha => (hunsatEq0 a (hcl a ha).1).mpr (hcl a ha).2,
                 fun a b hb => ⟨(hks a b hb).2.1, (hsubEq0 a (hks a b hb).1 b (hks a b hb).2.1).mpr (hks a b hb).2.2⟩,
                 fun hc => ?_⟩,
                fun h hh => ?_⟩
        · obtain ⟨hnc, hne⟩ := hcert hc
          refine ⟨fun a ha => ?_, fun hne' => hmodels0.mpr (hne hne')⟩
          obtain ⟨haM, hnotU, hiff⟩ := hnc a ha
          exact ⟨haM, fun hU => hnotU ((hunsatEq0 a haM).mp hU), fun b hbM =>
            (hsubEq0 a haM b hbM).trans (hiff b hbM)⟩
        · obtain ⟨hinc, hcon⟩ := hpure h hh
          refine ⟨fun hf => mt hmodels0.mp (hinc hf), fun ht => ?_⟩
          obtain ⟨hsat, huns, hsub⟩ := hcon ht
          exact ⟨hmodels0.mpr hsat,
            fun c => (huns c).trans ⟨fun ⟨hc, hu⟩ => ⟨hc, (hunsatEq0 c hc).mpr hu⟩,
                                     fun ⟨hc, hu⟩ => ⟨hc, (hunsatEq0 c hc).mp hu⟩⟩,
            fun a b => (hsub a b).trans ⟨fun ⟨ha, hb, hs⟩ => ⟨ha, hb, (hsubEq0 a ha b hb).mpr hs⟩,
                                         fun ⟨ha, hb, hs⟩ => ⟨ha, hb, (hsubEq0 a ha b hb).mp hs⟩⟩⟩
      | true =>
        simp only [hcust, ↓reduceIte, Observability.timed_eq] at hcls
        have hstrong : ∀ (g : IRI → DataRange) (h : ClassHierarchy),
            (classifyCoupledProblem (strengthenCustomData g p0) namedClasses numWorkers params).bind (·.pureHierarchy?) =
              some h → h.consistent = true →
            AllThatHolds (Satisfiable datatypeMap o)
              (fun c => Entails datatypeMap o [.subClassOf (.named c) (.named nothing)])
              (fun a b => Entails datatypeMap o [.subClassOf (.named a) (.named b)]) namedClasses h := by
          intro g h hh hc
          obtain ⟨sS, hsS, hpS⟩ := Option.bind_eq_some_iff.mp hh
          obtain ⟨⟨i', hm'⟩, hu, hsub⟩ := ((classifyCoupledProblem_sound_complete hclsCore hsS).2 h hpS).2 hc
          refine ⟨hmodels0.mpr ⟨strengthenInterp g p0 i', strengthenCustomData_models hcust hm'⟩,
            fun c hcm => ((hu c).mp hcm).1, fun a b hab => ⟨((hsub a b).mp hab).1, ((hsub a b).mp hab).2.1⟩,
            fun c hcN hent => (hu c).mpr ⟨hcN, fun i' hm' x => (hunsatEq0 c hcN).mp hent
              (strengthenInterp g p0 i') (strengthenCustomData_models hcust hm') x⟩,
            fun a ha b hb hent => (hsub a b).mpr ⟨ha, hb, fun i' hm' x => (hsubEq0 a ha b hb).mp hent
              (strengthenInterp g p0 i') (strengthenCustomData_models hcust hm') x⟩⟩
        obtain ⟨h, rfl, hinc, hcon⟩ := par2CustomData_spec
          (SatP := Satisfiable datatypeMap o)
          (UnsatP := fun c => Entails datatypeMap o [.subClassOf (.named c) (.named nothing)])
          (SubP := fun a b => Entails datatypeMap o [.subClassOf (.named a) (.named b)])
          (fun a ha b hb hent => (hsubEq0 a ha b hb).mpr fun i hm x hx => absurd hx ((hunsatEq0 a ha).mp hent i hm x))
          (fun h hh => by
            obtain ⟨sW, hsW, hpW⟩ := Option.bind_eq_some_iff.mp hh
            obtain ⟨hWinc, hWcon⟩ := (classifyCoupledProblem_sound_complete hclsCore hsW).2 h hpW
            refine ⟨fun hc hsat => ?_, fun hc => ?_⟩
            · obtain ⟨i, hm⟩ := hmodels0.mp hsat
              exact hWinc hc ⟨i, weakenCustomData_models hm⟩
            · obtain ⟨-, hWu, hWs⟩ := hWcon hc
              refine ⟨fun c hcm => ?_, fun a b hab => ?_⟩
              · obtain ⟨hcN, himp⟩ := (hWu c).mp hcm
                exact ⟨hcN, (hunsatEq0 c hcN).mpr fun i hm x => himp i (weakenCustomData_models hm) x⟩
              · obtain ⟨ha, hb, himp⟩ := (hWs a b).mp hab
                exact ⟨ha, hb, (hsubEq0 a ha b hb).mpr fun i hm x => himp i (weakenCustomData_models hm) x⟩)
          (fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl <;> exact hstrong _)
          (fun k hk => by
            obtain ⟨⟨hcl, hks, -⟩, -⟩ := analyzeSaturation_sound hk
            exact ⟨hcl, fun a b hb => (hks a b hb).2⟩)
          hcls
        refine ⟨⟨fun a ha => by simp at ha, fun a b hb => by simp at hb, fun hc => by cases hc⟩, fun h' hh => ?_⟩
        injection hh with hEq
        exact hEq ▸ ⟨hinc, hcon⟩

theorem classifyCoupledOrSeed_sound {o : Ontology} {namedClasses : List IRI} {numWorkers : Nat}
    {params : CoupledParams} {useBinaryAbsorption : Bool} {useNominalAbsorption : Bool} {s : SatSeedResult}
    (hcls : classifyCoupledOrSeed o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption = some s) :
    SatSeedSound o namedClasses s ∧
    ∀ h, s.pureHierarchy? = some h →
      (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
      (h.consistent = true →
        Satisfiable datatypeMap o ∧
        (∀ c, c ∈ h.unsatisfiable ↔
          c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
        (∀ a b, (a, b) ∈ h.subsumptions ↔
          a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  have h := classifyCoupledModule_sound (o := ModuleExtraction.dropUnusedPropertyAxioms o) hcls
  simpa only [SatSeedSound, ModuleExtraction.dropUnusedPropertyAxioms_entails_iff,
    ModuleExtraction.dropUnusedPropertyAxioms_sat_iff] using h

theorem classifyCoupled_sound_complete {o : Ontology} {namedClasses : List IRI} {numWorkers : Nat}
    {params : CoupledParams} {useBinaryAbsorption : Bool} {useNominalAbsorption : Bool}
    {h : ClassHierarchy}
    (hcls : classifyCoupled o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption = some h) :
    (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
    (h.consistent = true →
      Satisfiable datatypeMap o ∧
      (∀ c, c ∈ h.unsatisfiable ↔
        c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  unfold classifyCoupled at hcls
  obtain ⟨s, hs, hp⟩ := Option.bind_eq_some_iff.mp hcls
  exact (classifyCoupledOrSeed_sound hs).2 h hp

end Sabrina.OWL2.Classifiers
