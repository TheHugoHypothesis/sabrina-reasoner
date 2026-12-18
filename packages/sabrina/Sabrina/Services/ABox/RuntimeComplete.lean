import Sabrina.Services.ABox.SubDataComplete
import Sabrina.Services.ABox.MaterializeSound
import Sabrina.Services.ABox.CoupledMaterialize

/-!
# Completeness of the runtime materializer

`materializeOntologyRuntime` is the engine `--materialize` falls back to when the ABox abstraction
and the coupled engine decline. This file proves that it writes every entailed sub-class, type,
sub-object-property and same-individual axiom (`materializeOntologyRuntime_core_complete`). The
class and type filters are covered by the `subMissingFrom`/`typeMissingFrom` repairs. Every
sub-property or same-individual candidate the untrusted stages drop is refuted by a checked model
of `o` (the verified model, or a module model extended to a model of `o`).
-/

namespace Sabrina.OWL2.Materialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Profile
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.Classification

/-! ## 1. Refutation by checked models -/

/-- A checked module model refutes a sub-property its edge breaks. -/
theorem moduleModel?_not_entails_subObj {o : Ontology} {idx : LocalityIndex}
    {tctx? : Option TBoxFastCtx} {seed : Sig} {ext : Ontology} {m : SROIQDModel} {sig : Sig}
    {r s : IRI} {w v : m.graph.World}
    (hsat : Satisfiable datatypeMap o) (ht : TctxCovers o tctx?)
    (hdu : tctx?.isSome = true → disjointUnionSafe o = true)
    (hmod : moduleModel? o idx tctx? seed ext = some (m, sig))
    (hrSeed : seed.hasObj r = true) (hrTop : r ≠ topObjectProperty) (hrBot : r ≠ bottomObjectProperty)
    (hsTop : s ≠ topObjectProperty)
    (hrEdge : m.graph.edge r w v = true)
    (hsNo : sig.hasObj s = false ∨ m.graph.edge s w v = false) :
    ¬ Entails datatypeMap o [.subObjectProperty (.named r) (.named s)] := by
  obtain ⟨J, e, hJ, hσo, _, hobj, _⟩ := moduleModel?_model hsat ht hdu hmod
  intro hent
  obtain ⟨assign, hq⟩ := hent J hJ
  have hsub := hq _ (List.mem_singleton_self _) (e w) (e v)
  have hrx : J.objectProperties r (e w) (e v) :=
    (hobj r w v hrTop).mpr (by simp [restrictToSig, hrTop, hrBot, hσo r hrSeed, hrEdge])
  have hsx := (hobj s w v hsTop).mp (hsub hrx)
  simp only [restrictToSig, SROIQDModel.toInterpretation, hsTop, ↓reduceIte] at hsx
  by_cases hsBot : s = bottomObjectProperty
  · simp [hsBot] at hsx
  · by_cases hσs : sig.hasObj s = true
    · simp only [hsBot, hσs, ↓reduceIte] at hsx
      rcases hsNo with h1 | h2
      · rw [h1] at hσs; cases hσs
      · rw [h2] at hsx; cases hsx
    · simp [hsBot, hσs] at hsx

/-- The verified model of `o` refutes a sub-property its edge breaks. -/
theorem modelOf_not_entails_subObj {o : Ontology} {m : SROIQDModel} (hm : ModelOf o m)
    {r s : IRI} {w v : m.graph.World}
    (hrTop : r ≠ topObjectProperty) (hrBot : r ≠ bottomObjectProperty) (hsTop : s ≠ topObjectProperty)
    (hr : m.graph.edge r w v = true) (hs : m.graph.edge s w v = false) :
    ¬ Entails datatypeMap o [.subObjectProperty (.named r) (.named s)] := by
  obtain ⟨defs, p, hn, hmod⟩ := hm
  obtain ⟨hlit, hbi, hsatO⟩ := normalizeWithDefs_satisfies_bwd hn m.toInterpretation hmod
  intro hent
  obtain ⟨assign, hq⟩ := hent _ (satisfies_models hsatO)
  have hsub := hq _ (List.mem_singleton_self _) w v
  have hrx : ((withExpandedDefs m.toInterpretation defs hlit hbi).withAnonymous assign).objectProperties r w v := by
    show m.toInterpretation.objectProperties r w v
    simp [hrTop, hrBot, hr]
  have hsx := hsub hrx
  change m.toInterpretation.objectProperties s w v at hsx
  simp only [hsTop, ↓reduceIte] at hsx
  by_cases hsBot : s = bottomObjectProperty
  · simp [hsBot] at hsx
  · simp only [hsBot, ↓reduceIte] at hsx
    rw [hs] at hsx; cases hsx

/-- A model that separates two named individuals refutes their equality. -/
theorem modelOf_not_entails_same {o : Ontology} {m : SROIQDModel} (hm : ModelOf o m) {a b : IRI}
    (hne : m.indVal (.named a) ≠ m.indVal (.named b)) :
    ¬ Entails datatypeMap o [.sameIndividuals [.named a, .named b]] := by
  obtain ⟨defs, p, hn, hmod⟩ := hm
  obtain ⟨hlit, hbi, hsatO⟩ := normalizeWithDefs_satisfies_bwd hn m.toInterpretation hmod
  intro hent
  obtain ⟨assign, hq⟩ := hent _ (satisfies_models hsatO)
  have hs := hq _ (List.mem_singleton_self _)
  simp [axiomHolds, Interpretation.withAnonymous] at hs
  exact hne hs.1

/-! ## 2. Sub-object-property witnesses -/

theorem foldl_insertIf_contains {p : IRI → Bool} :
    ∀ (xs : List IRI) (acc : Std.HashSet IRI) (s : IRI),
      (acc.contains s = true ∨ (s ∈ xs ∧ p s = true)) →
      (xs.foldl (fun (acc : Std.HashSet IRI) x => if p x then acc.insert x else acc) acc).contains s = true
  | [], acc, s, h => by
    rcases h with h | ⟨h, _⟩
    · exact h
    · cases h
  | x :: xs, acc, s, h => by
    simp only [List.foldl_cons]
    apply foldl_insertIf_contains xs
    rcases h with h | ⟨hm, hp⟩
    · left
      split
      · simp [h]
      · exact h
    · rcases List.mem_cons.mp hm with rfl | hm
      · left; simp [hp]
      · right; exact ⟨hm, hp⟩

theorem groupRoleWitness_complete {o : Ontology} {idx : LocalityIndex} {tctx? : Option TBoxFastCtx}
    {props rs : List IRI} {rows : List (IRI × Std.HashSet IRI)}
    (hsat : Satisfiable datatypeMap o) (ht : TctxCovers o tctx?)
    (hdu : tctx?.isSome = true → disjointUnionSafe o = true)
    (hprops : ∀ p ∈ props, p ≠ topObjectProperty)
    (hrs : ∀ r ∈ rs, r ≠ topObjectProperty ∧ r ≠ bottomObjectProperty)
    (h : groupRoleWitness o idx tctx? props rs = some rows) :
    ∀ r S, (r, S) ∈ rows → ∀ s ∈ props, S.contains s = false →
      ¬ Entails datatypeMap o [.subObjectProperty (.named r) (.named s)] := by
  unfold groupRoleWitness at h
  obtain ⟨⟨m, sig⟩, hmod, hrows⟩ := Option.bind_eq_some_iff.mp h
  intro r S hmem s hs hS
  obtain ⟨⟨r0, i⟩, hri, hf⟩ := (mapM_some_spec _ _ hrows).1 (r, S) hmem
  have hr0 : r0 ∈ rs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hri)
  dsimp only at hf
  split at hf
  · rename_i hedge
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    rw [ModelIndex.edgeSet_eq] at hedge
    refine moduleModel?_not_entails_subObj hsat ht hdu hmod
      (by simp [Sig.hasObj, hr0]) (hrs _ hr0).1 (hrs _ hr0).2 (hprops s hs) hedge ?_
    by_cases hc : ((Std.HashSet.ofList sig.obj).contains s &&
        (ModelIndex.build m).edgeSet.containsAt (m.nomVal s!"urn:sabrina:subobj:a{i}",
          m.nomVal s!"urn:sabrina:subobj:b{i}") s) = true
    · have := foldl_insertIf_contains (p := fun x => (Std.HashSet.ofList sig.obj).contains x &&
          (ModelIndex.build m).edgeSet.containsAt (m.nomVal s!"urn:sabrina:subobj:a{i}",
            m.nomVal s!"urn:sabrina:subobj:b{i}") x) props {} s (Or.inr ⟨hs, hc⟩)
      exact absurd (this.symm.trans hS) (by decide)
    · simp only [Bool.and_eq_true, not_and, Std.HashSet.contains_ofList, List.contains_iff_mem,
        ModelIndex.edgeSet_eq] at hc
      by_cases hσ : s ∈ sig.obj
      · right; simpa using hc hσ
      · left; simpa [Sig.hasObj, List.contains_iff_mem] using hσ
  · cases hf

theorem foldl_insert_getElem? :
    ∀ (rows : List (IRI × Std.HashSet IRI)) (m0 : Std.HashMap IRI (Std.HashSet IRI)) (r : IRI)
      (S : Std.HashSet IRI),
      (rows.foldl (fun m rS => m.insert rS.1 rS.2) m0)[r]? = some S → m0[r]? = some S ∨ (r, S) ∈ rows
  | [], m0, r, S, h => .inl h
  | (k, v) :: xs, m0, r, S, h => by
    simp only [List.foldl_cons] at h
    rcases foldl_insert_getElem? xs _ r S h with h | h
    · rw [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i hk
        cases h
        exact .inr (by rw [beq_iff_eq.mp hk]; exact List.mem_cons_self)
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

theorem roleWitnessTry_complete {o : Ontology} {idx : LocalityIndex} {tc : Option TBoxFastCtx}
    {props rs : List IRI} {rows : List (IRI × Std.HashSet IRI)}
    (hsat : Satisfiable datatypeMap o) (ht : TctxCovers o tc)
    (hdu : tc.isSome = true → disjointUnionSafe o = true)
    (hprops : ∀ p ∈ props, p ≠ topObjectProperty)
    (hrs : ∀ r ∈ rs, r ≠ topObjectProperty ∧ r ≠ bottomObjectProperty)
    (h : roleWitnessTry o idx tc props rs = some rows) :
    ∀ r S, (r, S) ∈ rows → ∀ s ∈ props, S.contains s = false →
      ¬ Entails datatypeMap o [.subObjectProperty (.named r) (.named s)] := by
  unfold roleWitnessTry at h
  split at h
  · rename_i rows' hr
    cases h
    exact groupRoleWitness_complete hsat ht hdu hprops hrs hr
  · split at h
    · exact groupRoleWitness_complete hsat (tctxCovers_none o) (fun h => by cases h) hprops hrs h
    · cases h

theorem subPropWitnessSupers_complete {o : Ontology} {idx : LocalityIndex} {tctx? : Option TBoxFastCtx}
    {props missing : List IRI} {w : Nat}
    (hsat : Satisfiable datatypeMap o) (ht : TctxCovers o tctx?)
    (hprops : ∀ p ∈ props, p ≠ topObjectProperty ∧ p ≠ bottomObjectProperty)
    (hmiss : ∀ r ∈ missing, r ∈ props) :
    ∀ r S, (subPropWitnessSupers o idx tctx? props missing w)[r]? = some S →
      ∀ s ∈ props, S.contains s = false →
        ¬ Entails datatypeMap o [.subObjectProperty (.named r) (.named s)] := by
  intro r S hget
  unfold subPropWitnessSupers at hget
  dsimp only at hget
  rcases foldl_insert_getElem? _ _ r S hget with h | hmem
  · simp at h
  rw [Classifiers.mapIndependent_eq] at hmem
  obtain ⟨part, hp, hmemP⟩ := List.mem_flatMap.mp hmem
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hp
  have hchSub : ∀ a ∈ ch, a ∈ props := fun a ha => hmiss a (chunksOf_sub 8 missing ch hch a ha)
  let effTctx? := if disjointUnionSafe o then tctx? else none
  have hEffDu : effTctx?.isSome = true → disjointUnionSafe o = true := by
    intro his
    by_cases hd : disjointUnionSafe o = true
    · exact hd
    · simp [effTctx?, hd] at his
  have hEffTctx : TctxCovers o effTctx? := by
    by_cases hd : disjointUnionSafe o = true
    · simp only [effTctx?, hd, ↓reduceIte]; exact ht
    · simp only [effTctx?, hd, Bool.false_eq_true, ↓reduceIte]; exact tctxCovers_none o
  have hpT : ∀ p ∈ props, p ≠ topObjectProperty := fun p hp => (hprops p hp).1
  exact splitRetry_fst_mem
    (P := fun (sub : List IRI) (row : IRI × Std.HashSet IRI) =>
      (∀ a ∈ sub, a ∈ props) → ∀ s ∈ props, row.2.contains s = false →
        ¬ Entails datatypeMap o [.subObjectProperty (.named row.1) (.named s)])
    (fun sub ys hfy y hy hsub => by
      have hrs : ∀ r ∈ sub, r ≠ topObjectProperty ∧ r ≠ bottomObjectProperty :=
        fun r hr => hprops r (hsub r hr)
      exact roleWitnessTry_complete hsat hEffTctx hEffDu hpT hrs hfy y.1 y.2 hy)
    (fun _ _ _ hsub12 hp hsub2 => hp (fun a ha => hsub2 a (hsub12 a ha))) 3 ch (r, S) hmemP hchSub

/-- The verified model and its index, as `materializeExtraRuntime` builds them. -/
def MidxModel (o : Ontology) (midx? : Option (Sigma fun m => Problem × ModelIndex m)) : Prop :=
  ∀ m p mi, midx? = some ⟨m, p, mi⟩ → ModelOf o m ∧ mi = ModelIndex.build m

/-- **The sub-object-property pass is complete.** Every entailed `SubObjectPropertyOf` between
    distinct properties of `props` is written. -/
theorem materializeSubProps_complete {o : Ontology} {props : List IRI} {idx : LocalityIndex}
    {tctx? : Option TBoxFastCtx} {egoIdx? : Option ABoxEgoIndex}
    {midx? : Option (Sigma fun m => Problem × ModelIndex m)} {w : Nat} {L : List Axiom}
    (hsat : Satisfiable datatypeMap o) (ht : TctxCovers o tctx?) (hmi : MidxModel o midx?)
    (hprops : ∀ p ∈ props, p ≠ topObjectProperty ∧ p ≠ bottomObjectProperty)
    (h : materializeSubProps o props idx tctx? egoIdx? midx? w = some L) :
    ∀ r s, r ∈ props → s ∈ props → r ≠ s →
      Entails realDatatypeMap o [.subObjectProperty (.named r) (.named s)] →
      Axiom.subObjectProperty (.named r) (.named s) ∈ L := by
  intro r s hr hs hne hentR
  have hent : Entails datatypeMap o [.subObjectProperty (.named r) (.named s)] :=
    (entails_real_iff_all o _).mpr hentR
  unfold materializeSubProps at h
  dsimp only at h
  obtain ⟨checked, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  have hpair : (r, s) ∈ props.flatMap fun r => (props.filter fun s => r != s).map fun s => (r, s) :=
    List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, by simpa using hne⟩, rfl⟩⟩
  by_cases htold : (toldSubOf midx?).contains (r, s) = true
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨(r, s), List.mem_filter.mpr ⟨hpair, htold⟩, rfl⟩)
  refine List.mem_append_right _ (checkBatchRuntime_complete hc
    (List.mem_map.mpr ⟨(r, s), List.mem_filter.mpr ⟨hpair, ?_⟩, rfl⟩) hentR)
  simp only [Bool.not_eq_true] at htold
  simp only [htold, Bool.not_false, Bool.true_and, Bool.not_eq_true']
  have hmiss : ∀ r ∈ subPropMissing midx? props, r ∈ props := by
    intro r hr
    unfold subPropMissing at hr
    split at hr
    · exact (List.mem_filter.mp hr).1
    · exact hr
  cases hW : (subPropWitnessSupers o idx tctx? props (subPropMissing midx? props) w)[r]? with
  | some supers =>
    simp only [subPropRefuted, hW]
    cases hcs : supers.contains s with
    | true => rfl
    | false =>
      exact absurd hent (subPropWitnessSupers_complete hsat ht hprops hmiss r supers hW s hs hcs)
  | none =>
    cases hmid : midx? with
    | none => rw [hmid] at hW; simp [subPropRefuted, hW]
    | some x =>
      rw [hmid] at hW
      obtain ⟨m, p, mi⟩ := x
      obtain ⟨hmo, rfl⟩ := hmi m p mi hmid
      simp only [subPropRefuted, hW]
      cases hany : ((ModelIndex.build m).edgesByRole.getD r []).any
          (fun (u, v) => !(ModelIndex.build m).edgeSet.containsAt (u, v) s) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨⟨u, v⟩, huv, hns⟩ := List.any_eq_true.mp hany
        have hre := (ModelIndex.mem_edgesByRole_iff m r u v).mp huv
        simp only [Bool.not_eq_true', ModelIndex.edgeSet_eq] at hns
        exact modelOf_not_entails_subObj hmo (hprops r hr).1 (hprops r hr).2 (hprops s hs).1 hre hns hent

/-! ## 3. Same individuals -/

theorem mem_sameIndPairs_byWorld {world : IRI → Nat} :
    ∀ (xs : List (IRI × Nat)) (m0 : Std.HashMap Nat (List (IRI × Nat))) (x : IRI × Nat),
      (x ∈ m0.getD (world x.1) [] ∨ x ∈ xs) →
      x ∈ (xs.foldl (fun m ai => m.insert (world ai.1) (ai :: m.getD (world ai.1) [])) m0).getD
        (world x.1) []
  | [], _, _, h => by
    rcases h with h | h
    · exact h
    · cases h
  | y :: ys, m0, x, h => by
    simp only [List.foldl_cons]
    apply mem_sameIndPairs_byWorld ys
    rcases h with h | h
    · left
      rw [Std.HashMap.getD_insert]
      split
      · rename_i hk
        rw [beq_iff_eq.mp hk]
        exact List.mem_cons_of_mem _ h
      · exact h
    · rcases List.mem_cons.mp h with rfl | h
      · left
        simp
      · right
        exact h

theorem sameIndPairs_cover {inds : List IRI} {world : IRI → Nat} {a b : IRI}
    (ha : a ∈ inds) (hb : b ∈ inds) (hne : a ≠ b) (hw : world a = world b) :
    (a, b) ∈ sameIndPairs inds world ∨ (b, a) ∈ sameIndPairs inds world := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
  have hai : (a, i) ∈ inds.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hi
  have hbj : (b, j) ∈ inds.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hj
  have hij : i ≠ j := fun h => hne (by subst h; rw [hi] at hj; exact Option.some.inj hj)
  have gA := mem_sameIndPairs_byWorld (world := world) inds.zipIdx {} (a, i) (.inr hai)
  have gB := mem_sameIndPairs_byWorld (world := world) inds.zipIdx {} (b, j) (.inr hbj)
  unfold sameIndPairs
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · left
    exact List.mem_flatMap.mpr ⟨(a, i), hai, List.mem_map.mpr ⟨(b, j),
      List.mem_filter.mpr ⟨by simpa [hw] using gB, by simpa using h⟩, rfl⟩⟩
  · right
    exact List.mem_flatMap.mpr ⟨(b, j), hbj, List.mem_map.mpr ⟨(a, i),
      List.mem_filter.mpr ⟨by simpa [hw] using gA, by simpa using h⟩, rfl⟩⟩

theorem entails_same_symm {dm : DatatypeMap} {o : Ontology} {a b : IRI}
    (h : Entails dm o [.sameIndividuals [.named a, .named b]]) :
    Entails dm o [.sameIndividuals [.named b, .named a]] := by
  intro I hI
  obtain ⟨assign, hq⟩ := h I hI
  refine ⟨assign, fun ax hax => ?_⟩
  rw [List.mem_singleton.mp hax]
  have := hq _ (List.mem_singleton_self _)
  simp only [axiomHolds, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at this ⊢
  exact ⟨⟨this.2.2, this.2.1⟩, this.1.2, this.1.1⟩

/-- **The same-individual pass is complete.** Every entailed `SameIndividual` between distinct
    individuals of `inds` is written, in one order or the other. -/
theorem materializeSameInds_complete {o : Ontology} {inds : List IRI} {idx : LocalityIndex}
    {tctx? : Option TBoxFastCtx} {egoIdx? : Option ABoxEgoIndex}
    {midx? : Option (Sigma fun m => Problem × ModelIndex m)} {w : Nat} {L : List Axiom}
    (hmi : MidxModel o midx?)
    (h : materializeSameInds o inds idx tctx? egoIdx? midx? w = some L) :
    ∀ a b, a ∈ inds → b ∈ inds → a ≠ b →
      Entails realDatatypeMap o [.sameIndividuals [.named a, .named b]] →
      Axiom.sameIndividuals [.named a, .named b] ∈ L ∨ Axiom.sameIndividuals [.named b, .named a] ∈ L := by
  intro a b ha hb hne hentR
  unfold materializeSameInds at h
  have key : ∀ world : IRI → Nat, world a = world b →
      checkBatchRuntime o idx none egoIdx? w ((sameIndPairs inds world).map fun ab =>
        .sameIndividuals [.named ab.1, .named ab.2]) = some L →
      Axiom.sameIndividuals [.named a, .named b] ∈ L ∨ Axiom.sameIndividuals [.named b, .named a] ∈ L := by
    intro world hw hc
    rcases sameIndPairs_cover ha hb hne hw with hp | hp
    · exact .inl (checkBatchRuntime_complete hc (List.mem_map.mpr ⟨_, hp, rfl⟩) hentR)
    · exact .inr (checkBatchRuntime_complete hc (List.mem_map.mpr ⟨_, hp, rfl⟩) (entails_same_symm hentR))
  cases hmid : midx? with
  | none =>
    rw [hmid] at h
    exact key _ rfl h
  | some x =>
    rw [hmid] at h
    obtain ⟨m, p, mi⟩ := x
    obtain ⟨hmo, rfl⟩ := hmi m p mi hmid
    refine key _ ?_ h
    show ((ModelIndex.build m).indVal (.named a)).val = ((ModelIndex.build m).indVal (.named b)).val
    rw [ModelIndex.indVal_eq, ModelIndex.indVal_eq]
    refine Classical.byContradiction fun hneq => modelOf_not_entails_same hmo (fun he => hneq (by rw [he]))
      ((entails_real_iff_all o _).mpr hentR)

/-! ## 4. The runtime engine -/

theorem entails_of_mem {dm : DatatypeMap} {O : Ontology} {ax : Axiom} (h : ax ∈ O) :
    Entails dm O [ax] := by
  intro I ⟨assign, hI⟩
  exact ⟨assign, fun a ha => by rw [List.mem_singleton.mp ha]; exact hI _ h⟩

theorem collectNamedObjectProperties_ne {o : Ontology} {decls : List EntityDecl} {p : IRI}
    (h : p ∈ collectNamedObjectProperties o decls) : p ≠ topObjectProperty ∧ p ≠ bottomObjectProperty := by
  unfold collectNamedObjectProperties at h
  rcases List.mem_append.mp (dedupList_mem h) with h | h
  · have := (List.mem_filter.mp h).2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact this
  · obtain ⟨d, -, hd⟩ := List.mem_filterMap.mp h
    split at hd
    · rename_i hc
      cases hd
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      exact ⟨hc.1.2, hc.2⟩
    · cases hd

theorem realizeFromHierarchyWithModelRuntime_individuals {o : Ontology} {decls : List EntityDecl}
    {hier : ClassHierarchy} {w : Nat} {vm? : Option SROIQDModel} {aux : Option IRI}
    {vp? : Option Problem} {r : RealizationResult}
    (h : realizeFromHierarchyWithModelRuntime o decls hier w vm? aux vp? = some r) :
    r.individuals = collectNamedIndividuals o decls := by
  unfold realizeFromHierarchyWithModelRuntime at h
  dsimp only at h
  split at h
  · cases h; rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl

/-- **Core completeness of the runtime materializer.** On a consistent result, the written axioms
    with `o` entail every entailed `SubClassOf` and `ClassAssertion` over the output classes,
    `SubObjectPropertyOf` between distinct named object properties, and `SameIndividual` between
    distinct named individuals, for each kind the options ask for. -/
theorem materializeOntologyRuntime_core_complete {o : Ontology} {decls : List EntityDecl}
    {opts : MaterializeOptions} {w : Nat} {aux : Option IRI} {strategy : Strategy}
    {res : MaterializeResult}
    (h : materializeOntologyRuntime o decls opts w aux strategy = some res)
    (hc : res.consistent = true) :
    (CoupledMaterialize.wantSub opts = true → ∀ a b,
      a ∈ collectOutputClasses o decls aux → b ∈ collectOutputClasses o decls aux →
      Entails realDatatypeMap o [.subClassOf (.named a) (.named b)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ res.inferredAxioms)) [.subClassOf (.named a) (.named b)]) ∧
    (CoupledMaterialize.wantTypes opts = true → ∀ a c,
      a ∈ collectNamedIndividuals o decls → c ∈ collectOutputClasses o decls aux →
      Entails realDatatypeMap o [.classAssertion (.named c) (.named a)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ res.inferredAxioms)) [.classAssertion (.named c) (.named a)]) ∧
    (opts.includeSubObjectProperties = true → ∀ r s,
      r ∈ collectNamedObjectProperties o decls → s ∈ collectNamedObjectProperties o decls → r ≠ s →
      Entails realDatatypeMap o [.subObjectProperty (.named r) (.named s)] →
      Entails realDatatypeMap (hierarchyFacts (o ++ res.inferredAxioms)) [.subObjectProperty (.named r) (.named s)]) ∧
    (opts.includeSameIndividuals = true → ∀ a b,
      a ∈ collectNamedIndividuals o decls → b ∈ collectNamedIndividuals o decls → a ≠ b →
      Entails realDatatypeMap o [.sameIndividuals [.named a, .named b]] →
      Entails realDatatypeMap (hierarchyFacts (o ++ res.inferredAxioms)) [.sameIndividuals [.named a, .named b]]) := by
  have hA := RealAgree.universal o
  unfold materializeOntologyRuntime at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨hier, hcls, h⟩ := h
  have hm0 : ∀ m, (proposeVerifiedModel o).map Prod.fst = some m → ModelOf o m := by
    intro m hm
    obtain ⟨⟨m', q⟩, hq, he⟩ := Option.map_eq_some_iff.mp hm
    cases he
    exact proposeVerifiedModel_modelOf hq
  have hp0 : ∀ p, (proposeVerifiedModel o).map Prod.snd = some p →
      ∃ defs, normalizeWithDefs o = some (defs, p) := by
    intro p hp
    obtain ⟨⟨m', q⟩, hq, he⟩ := Option.map_eq_some_iff.mp hp
    cases he
    exact proposeVerifiedModel_normalize hq
  have hh := classifyOntologyFastWithModelRuntime_correct hA hm0 hcls
  simp only [Option.getD_none] at hh
  cases hcon : hier.consistent with
  | false =>
    rw [hcon] at h
    simp only [Bool.not_false, ↓reduceIte, pure, Option.some.injEq] at h
    subst h; cases hc
  | true =>
  rw [hcon] at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
  obtain ⟨real, hreal, extra, hextra, h⟩ := h
  simp only [pure, Option.some.injEq] at h
  subst h
  obtain ⟨hSat, -, hSub⟩ := hh.2 hcon
  have hR := realizeFromHierarchyWithModelRuntime_correct hA hh hm0 hp0 hreal
  have hrc : real.consistent = true := by
    cases hr : real.consistent
    · exact absurd hSat (hR.1 hr)
    · rfl
  obtain ⟨-, hEnt, hCov⟩ := hR.2 hrc
  have hInds := realizeFromHierarchyWithModelRuntime_individuals hreal
  dsimp only
  generalize hCT : materializedClassAxioms hier opts ++ materializedTypeAxioms real opts = clsTyp
  generalize hAT : (real.entries.flatMap fun e => e.allTypes.map fun c => (e.individual, c)) = allTypes
  -- every raw axiom is asserted or written
  have hw : ∀ ax ∈ clsTyp ++ CoupledMaterialize.subMissingFrom hier.subsumptions opts clsTyp ++
      CoupledMaterialize.typeMissingFrom hier.subsumptions allTypes opts clsTyp ++ extra,
      ax ∈ o ++ freshAxioms o (clsTyp ++ CoupledMaterialize.subMissingFrom hier.subsumptions opts clsTyp ++
        CoupledMaterialize.typeMissingFrom hier.subsumptions allTypes opts clsTyp ++ extra) := by
    intro ax hax
    rcases mem_freshAxioms_complete (o := o) hax with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ h2
  have hHold : ∀ (J : Interpretation realDatatypeMap) (assign : _),
      satisfies (J.withAnonymous assign) (hierarchyFacts (o ++ freshAxioms o (clsTyp ++
        CoupledMaterialize.subMissingFrom hier.subsumptions opts clsTyp ++
        CoupledMaterialize.typeMissingFrom hier.subsumptions allTypes opts clsTyp ++ extra))) →
      (∀ ax ∈ clsTyp, ax.isHierarchyFact = true → axiomHolds (J.withAnonymous assign) ax) ∧
      (∀ ax ∈ CoupledMaterialize.subMissingFrom hier.subsumptions opts clsTyp,
        ax.isHierarchyFact = true → axiomHolds (J.withAnonymous assign) ax) ∧
      (∀ ax ∈ CoupledMaterialize.typeMissingFrom hier.subsumptions allTypes opts clsTyp,
        ax.isHierarchyFact = true → axiomHolds (J.withAnonymous assign) ax) := by
    intro J assign hJ
    refine ⟨fun ax hax hf => holds_of_hierarchyFacts hJ (hw ax ?_) hf,
      fun ax hax hf => holds_of_hierarchyFacts hJ (hw ax ?_) hf,
      fun ax hax hf => holds_of_hierarchyFacts hJ (hw ax ?_) hf⟩
    · simp [hax]
    · simp [hax]
    · simp [hax]
  have hExtraMem : ∀ ax ∈ extra, ax.isHierarchyFact = true →
      Entails realDatatypeMap (hierarchyFacts (o ++ freshAxioms o (clsTyp ++
      CoupledMaterialize.subMissingFrom hier.subsumptions opts clsTyp ++
      CoupledMaterialize.typeMissingFrom hier.subsumptions allTypes opts clsTyp ++ extra))) [ax] :=
    fun ax hax hf => entails_hierarchyFacts_of_mem (hw ax (List.mem_append_right _ hax)) hf
  -- the extra passes
  have hsatD : Satisfiable datatypeMap o := (satisfiable_real_iff_all o).mpr hSat
  have hExtra : ∀ (b : Bool) (hb : b = true), (opts.includeSubObjectProperties ||
      opts.includeObjectPropertyAssertions || opts.includeSameIndividuals ||
      opts.includeDataPropertyAssertions) = true →
      ∃ sub same, sub ++ same ⊆ extra ∧
        (opts.includeSubObjectProperties = true →
          materializeSubProps o (collectNamedObjectProperties o decls) (LocalityIndex.build o)
            (extraTctx o (proposeVerifiedModel o)) (extraEgo o real.individuals)
            (extraMidx (proposeVerifiedModel o)) w = some sub) ∧
        (opts.includeSameIndividuals = true →
          materializeSameInds o real.individuals (LocalityIndex.build o)
            (extraTctx o (proposeVerifiedModel o)) (extraEgo o real.individuals)
            (extraMidx (proposeVerifiedModel o)) w = some same) := by
    intro _ _ hgate
    unfold optPart at hextra
    rw [ite_eq_left hgate] at hextra
    unfold materializeExtraRuntime at hextra
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hextra
    obtain ⟨sub, hsub, obj, -, same, hsame, dat, -, rfl⟩ := hextra
    refine ⟨sub, same, fun x hx => ?_, fun hi => ?_, fun hi => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx <;> simp [hx]
    · unfold optPart at hsub
      rw [ite_eq_left hi] at hsub
      simpa [hi] using hsub
    · unfold optPart at hsame
      rw [ite_eq_left hi] at hsame
      exact hsame
  have hTc : TctxCovers o (extraTctx o (proposeVerifiedModel o)) := by
    unfold extraTctx
    cases proposeVerifiedModel o with
    | none => exact tctxCovers_none o
    | some mp => exact tctxCovers_build
  have hMi : MidxModel o (extraMidx (proposeVerifiedModel o)) := by
    intro m p mi hmi
    unfold extraMidx at hmi
    obtain ⟨⟨m', q⟩, hq, he⟩ := Option.map_eq_some_iff.mp hmi
    cases he
    exact ⟨proposeVerifiedModel_modelOf hq, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hws a b ha hb hent
    have hab : (a, b) ∈ hier.subsumptions := (hSub a b).mpr ⟨ha, hb, hent⟩
    intro J ⟨assign, hJ⟩
    refine ⟨assign, fun ax hax => ?_⟩
    rw [List.mem_singleton.mp hax]
    obtain ⟨h1, h2, -⟩ := hHold J assign hJ
    exact CoupledMaterialize.subMissingFrom_complete h1 h2 hws a b hab
  · intro hwt a c ha hc' hent
    rw [← hInds] at ha
    obtain ⟨e, heMem, heInd⟩ := hCov a (hInds ▸ ha)
    have hcAll : c ∈ e.allTypes := ((hEnt e heMem).2.1 c).mpr ⟨hc', by rwa [heInd]⟩
    have hac : (a, c) ∈ allTypes := by
      rw [← hAT]
      exact List.mem_flatMap.mpr ⟨e, heMem, List.mem_map.mpr ⟨c, hcAll, by simp [heInd]⟩⟩
    intro J ⟨assign, hJ⟩
    refine ⟨assign, fun ax hax => ?_⟩
    rw [List.mem_singleton.mp hax]
    obtain ⟨h1, h2, h3⟩ := hHold J assign hJ
    exact CoupledMaterialize.typeMissingFrom_complete h1 h2 h3 hwt a c hac
  · intro hi r s hr hs hne hent
    obtain ⟨sub, same, hsub, hS, -⟩ := hExtra true rfl (by simp [hi])
    exact hExtraMem _ (hsub (List.mem_append_left _ (materializeSubProps_complete hsatD hTc hMi
      (fun p hp => collectNamedObjectProperties_ne hp) (hS hi) r s hr hs hne hent))) rfl
  · intro hi a b ha hb hne hent
    obtain ⟨sub, same, hsub, -, hQ⟩ := hExtra true rfl (by simp [hi])
    rw [← hInds] at ha hb
    rcases materializeSameInds_complete hMi (hQ hi) a b ha hb hne hent with hm | hm
    · exact hExtraMem _ (hsub (List.mem_append_right _ hm)) rfl
    · have := hExtraMem _ (hsub (List.mem_append_right _ hm)) rfl
      exact entails_same_symm this

end Sabrina.OWL2.Materialize
