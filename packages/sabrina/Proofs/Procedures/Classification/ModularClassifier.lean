import Sabrina.Procedures.Classification.ModularClassifier
import Proofs.Procedures.Classification.CoupledClassifier
import Proofs.Procedures.Classification.HierarchyBuild
import Proofs.Frontend.Preprocess.Locality

/-! Proofs about `Sabrina.Procedures.Classification.ModularClassifier`. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SatGraph.Coupled

/-! ### 1. Collection & signature helpers -/

private theorem mem_buildSignatureSet_iff (xs : List IRI) (c : IRI) :
    (buildSignatureSet xs).contains c = true ↔ c ∈ xs := by
  have go : ∀ (s : Std.HashSet IRI) (ys : List IRI),
      (ys.foldl (fun s x => s.insert x) s).contains c = true ↔ s.contains c = true ∨ c ∈ ys := by
    intro s ys
    induction ys generalizing s with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons, ih, Std.HashSet.contains_insert]
      simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
      constructor
      · rintro ((rfl | hs) | hys)
        · exact .inr (.inl rfl)
        · exact .inl hs
        · exact .inr (.inr hys)
      · rintro (hs | rfl | hys)
        · exact .inl (.inr hs)
        · exact .inl (.inl rfl)
        · exact .inr hys
  simpa [buildSignatureSet] using go {} xs

private theorem mem_modNamedClasses_iff (namedClassSet : Std.HashSet IRI) (sigCls : List IRI)
    (c : IRI) :
    c ∈ modNamedClasses namedClassSet sigCls ↔ namedClassSet.contains c = true ∧ c ∈ sigCls := by
  have go : ∀ (ys : List IRI) (seen : Std.HashSet IRI) (arr : Array IRI),
      (∀ x, seen.contains x = true ↔ x ∈ arr) →
      (∀ x ∈ arr, namedClassSet.contains x = true) →
      (c ∈ (ys.foldl (fun (acc : Std.HashSet IRI × Array IRI) x =>
        if namedClassSet.contains x && !acc.1.contains x then (acc.1.insert x, acc.2.push x)
        else acc) (seen, arr)).2 ↔ c ∈ arr ∨ (namedClassSet.contains c = true ∧ c ∈ ys)) := by
    intro ys
    induction ys with
    | nil => intro seen arr _ _; simp
    | cons y ys ih =>
      intro seen arr hinv hsub
      simp only [List.foldl_cons, List.mem_cons]
      by_cases hy : namedClassSet.contains y = true ∧ (!seen.contains y) = true
      · have hcond : (namedClassSet.contains y && !seen.contains y) = true := by simp [hy.1, hy.2]
        rw [ite_eq_left hcond, ih]
        · constructor
          · rintro (h | ⟨hc, hys⟩)
            · rcases Array.mem_push.mp h with ha | rfl
              · exact .inl ha
              · exact .inr ⟨hy.1, .inl rfl⟩
            · exact .inr ⟨hc, .inr hys⟩
          · rintro (ha | ⟨hc, rfl | hys⟩)
            · exact .inl (Array.mem_push.mpr (.inl ha))
            · exact .inl (Array.mem_push.mpr (.inr rfl))
            · exact .inr ⟨hc, hys⟩
        · intro x
          rw [Std.HashSet.contains_insert, Array.mem_push]
          simp only [Bool.or_eq_true, beq_iff_eq, hinv]
          constructor
          · rintro (rfl | h)
            · exact .inr rfl
            · exact .inl h
          · rintro (h | rfl)
            · exact .inr h
            · exact .inl rfl
        · intro x hx
          rcases Array.mem_push.mp hx with ha | rfl
          · exact hsub x ha
          · exact hy.1
      · have hcond : (namedClassSet.contains y && !seen.contains y) = false := by
          cases h1 : namedClassSet.contains y <;> cases h2 : seen.contains y <;> simp_all
        rw [ite_eq_right (by simp [hcond]), ih _ _ hinv hsub]
        constructor
        · rintro (ha | ⟨hc, hys⟩)
          · exact .inl ha
          · exact .inr ⟨hc, .inr hys⟩
        · rintro (ha | ⟨hc, rfl | hys⟩)
          · exact .inl ha
          · have hseen : seen.contains c = true := by
              cases h2 : seen.contains c
              · exfalso; exact hy ⟨hc, by simp [h2]⟩
              · rfl
            exact .inl ((hinv c).mp hseen)
          · exact .inr ⟨hc, hys⟩
  unfold modNamedClasses
  rw [Array.mem_toList_iff, go sigCls {} #[] (by simp) (by simp)]
  simp

private theorem mem_groupModSubs_iff (pairs : List (IRI × IRI)) (a b : IRI) :
    b ∈ (groupModSubs pairs).getD a #[] ↔ (a, b) ∈ pairs := by
  have go : ∀ (m : Std.HashMap IRI (Array IRI)) (ps : List (IRI × IRI)),
      b ∈ (ps.foldl (fun m ab => m.alter ab.1 fun o => some ((o.getD #[]).push ab.2)) m).getD a #[] ↔
        b ∈ m.getD a #[] ∨ (a, b) ∈ ps := by
    intro m ps
    induction ps generalizing m with
    | nil => simp
    | cons p ps ih =>
      rcases p with ⟨x, y⟩
      rw [List.foldl_cons, ih]
      simp only [List.mem_cons, Prod.mk.injEq]
      rw [Std.HashMap.getD_alter]
      by_cases hxa : x = a
      · subst hxa
        simp only [beq_self_eq_true, ↓reduceIte, Option.getD_some, Array.mem_push]
        rw [← Std.HashMap.getD_eq_getD_getElem?]
        constructor
        · rintro ((hm | rfl) | hps)
          · exact .inl hm
          · exact .inr (.inl ⟨trivial, rfl⟩)
          · exact .inr (.inr hps)
        · rintro (hm | ⟨_, hby⟩ | hps)
          · exact .inl (.inl hm)
          · exact .inl (.inr hby)
          · exact .inr hps
      · have hne : (x == a) = false := beq_false_of_ne hxa
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (h | h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | ⟨h1, _⟩ | h)
          · exact .inl h
          · exact absurd h1.symm hxa
          · exact .inr h
  simpa [groupModSubs] using go {} pairs

private theorem mem_unsatSet_iff (xs : List IRI) (c : IRI) :
    (xs.foldl (·.insert ·) ({} : Std.HashSet IRI)).contains c = true ↔ c ∈ xs := by
  simpa [buildSignatureSet] using mem_buildSignatureSet_iff xs c

private theorem mem_addThingIfNamed_iff (hasThing : Bool) (sups : Array IRI) (b : IRI) :
    b ∈ addThingIfNamed hasThing sups ↔ b ∈ sups ∨ (hasThing = true ∧ b = thing) := by
  unfold addThingIfNamed
  cases hasThing with
  | false => simp
  | true =>
    cases hc : sups.contains thing with
    | true =>
      simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hmem : thing ∈ sups := Array.contains_iff_mem.mp hc
      constructor
      · exact .inl
      · rintro (hb | ⟨_, rfl⟩)
        · exact hb
        · exact hmem
    | false =>
      simp only [Bool.true_and, Bool.not_false, ↓reduceIte, Array.mem_push, true_and]

/-! ### 2. Locality entailment lemmas over `σ` -/

private theorem entails_thing (o : Ontology) (a : IRI) :
    Entails datatypeMap o [.subClassOf (.named a) (.named thing)] := by
  rintro i ⟨assign, _⟩
  refine ⟨assign, fun q hq => ?_⟩
  simp only [List.mem_singleton] at hq
  subst hq
  intro x _
  exact i.thingExt x

private theorem entails_of_unsat (o : Ontology) {a b : IRI}
    (hu : Entails datatypeMap o [.subClassOf (.named a) (.named nothing)]) :
    Entails datatypeMap o [.subClassOf (.named a) (.named b)] := by
  rintro i hi
  obtain ⟨assign, hq⟩ := hu i hi
  refine ⟨assign, fun q hm => ?_⟩
  simp only [List.mem_singleton] at hm
  subst hm
  intro x hx
  exact absurd (hq _ (List.mem_singleton.mpr rfl) x hx) (i.nothingExt x)

private theorem exprSig_named_subset {σ : Sig} {c : IRI}
    (hc : σ.hasCls c = true ∨ c = thing ∨ c = nothing) :
    (exprSig (.named c)).Subset σ := by
  refine ⟨fun x hx => ?_, fun _ h => ?_, fun _ h => ?_⟩
  · simp only [exprSig, Sig.addCls, Sig.empty, Sig.hasCls] at hx
    split at hx
    · simp at hx
    · rename_i hne
      simp only [Bool.or_eq_true, beq_iff_eq] at hne
      have hxc : x = c := by
        simp [addUnique] at hx
        exact hx
      subst hxc
      rcases hc with h1 | h2 | h3
      · exact h1
      · exact absurd (.inl h2) hne
      · exact absurd (.inr h3) hne
  · unfold exprSig Sig.addCls at h; split at h <;> simp [Sig.empty, Sig.hasObj] at h
  · unfold exprSig Sig.addCls at h; split at h <;> simp [Sig.empty, Sig.hasData] at h

private theorem mem_foldl_addUnique (xs ys : List IRI) (x : IRI) :
    x ∈ ys.foldl addUnique xs ↔ x ∈ xs ∨ x ∈ ys := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, mem_addUnique, List.mem_cons]
    constructor
    · rintro ((rfl | hx) | hys)
      · exact .inr (.inl rfl)
      · exact .inl hx
      · exact .inr (.inr hys)
    · rintro (hx | rfl | hys)
      · exact .inl (.inr hx)
      · exact .inl (.inl rfl)
      · exact .inr hys

private theorem subClass_axiomSig_subset {σ : Sig} {a b : IRI}
    (ha : σ.hasCls a = true ∨ a = thing ∨ a = nothing)
    (hb : σ.hasCls b = true ∨ b = thing ∨ b = nothing) :
    (axiomSig (.subClassOf (.named a) (.named b))).Subset σ := by
  have haS := exprSig_named_subset ha
  have hbS := exprSig_named_subset hb
  refine ⟨fun c hc => ?_, fun r hr => ?_, fun p hp => ?_⟩
  · simp only [axiomSig, Sig.union, Sig.hasCls, List.contains_iff_mem, mem_foldl_addUnique] at hc
    rcases hc with h | h
    · exact haS.1 c (List.contains_iff_mem.mpr h)
    · exact hbS.1 c (List.contains_iff_mem.mpr h)
  · simp only [axiomSig, Sig.union, Sig.hasObj, List.contains_iff_mem, mem_foldl_addUnique] at hr
    rcases hr with h | h
    · exact haS.2.1 r (List.contains_iff_mem.mpr h)
    · exact hbS.2.1 r (List.contains_iff_mem.mpr h)
  · simp only [axiomSig, Sig.union, Sig.hasData, List.contains_iff_mem, mem_foldl_addUnique] at hp
    rcases hp with h | h
    · exact haS.2.2 p (List.contains_iff_mem.mpr h)
    · exact hbS.2.2 p (List.contains_iff_mem.mpr h)

private theorem not_entails_sub_of_absent_sig {o M : Ontology} {seed σ : Sig}
    {a b : IRI} (hv : ValidBotModule o seed M σ)
    (haSig : σ.hasCls a = true)
    (ha : ¬ Entails datatypeMap o [.subClassOf (.named a) (.named nothing)])
    (hb : σ.hasCls b = false) (hTop : b ≠ thing) :
    ¬ Entails datatypeMap o [.subClassOf (.named a) (.named b)] := by
  have hv' : ValidBotModule o (exprSig (.named a)) M σ :=
    ⟨hv.subset, exprSig_named_subset (.inl haSig), hv.modSig, hv.localRest⟩
  exact hv'.not_entails_sub_of_absent ha hb hTop

/-! ### 3. Accumulator invariant and soundness proof -/

private def ModAccSound (o : Ontology) (namedClasses : List IRI) (acc : ModAcc) : Prop :=
  (∀ a ∈ acc.clashed, a ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named nothing)]) ∧
  (∀ a, acc.clashedSet.contains a = true →
    a ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named nothing)]) ∧
  (∀ a, ∀ b ∈ acc.knownSups.getD a #[],
    b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)]) ∧
  (∀ a ∈ acc.nonCritical, a ∈ namedClasses ∧
    ¬ Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] ∧
    ∀ b ∈ namedClasses,
      Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔ b ∈ acc.knownSups.getD a #[]) ∧
  (acc.consistent = true → Satisfiable datatypeMap o)

private theorem modAccSound_empty (o : Ontology) (namedClasses : List IRI) :
    ModAccSound o namedClasses {} := by
  refine ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ h => by simp at h,
    fun _ h => by simp at h, fun h => by cases h⟩

private theorem absorbModClass_sound {o modB : Ontology} {seed sigB : Sig}
    {namedClasses modClasses : List IRI} {hasThing : Bool}
    {unsatSet : Std.HashSet IRI} {subMap : Std.HashMap IRI (Array IRI)} {acc : ModAcc}
    (hv : ValidBotModule o seed modB sigB)
    (hThing : hasThing = true ↔ thing ∈ namedClasses)
    (hModMem : ∀ c, c ∈ modClasses ↔ c ∈ namedClasses ∧ sigB.hasCls c = true)
    (hUnsat : ∀ c, unsatSet.contains c = true ↔
      c ∈ modClasses ∧ Entails datatypeMap modB [.subClassOf (.named c) (.named nothing)])
    (hSub : ∀ x y, y ∈ subMap.getD x #[] ↔
      x ∈ modClasses ∧ y ∈ modClasses ∧ Entails datatypeMap modB [.subClassOf (.named x) (.named y)])
    (hAcc : ModAccSound o namedClasses acc)
    {a : IRI} (haMod : a ∈ modClasses) :
    ModAccSound o namedClasses (absorbModClass hasThing unsatSet subMap acc a) := by
  obtain ⟨haNamed, haSig⟩ := (hModMem a).mp haMod
  have haUnsatIff :
      Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] ↔
      Entails datatypeMap modB [.subClassOf (.named a) (.named nothing)] :=
    hv.entails_iff_of_signature fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact subClass_axiomSig_subset (.inl haSig) (.inr (.inr rfl))
  unfold absorbModClass
  split
  · exact hAcc
  · rename_i hNotSettled
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hNotSettled
    obtain ⟨hNotCl, hNotNC⟩ := hNotSettled
    split
    · rename_i hUa
      have huMod := ((hUnsat a).mp hUa).2
      have huO := haUnsatIff.mpr huMod
      obtain ⟨hcl, hcs, hks, hnc, hcon⟩ := hAcc
      refine ⟨fun x hx => ?_, fun x hx => ?_, hks, hnc, hcon⟩
      · rcases Array.mem_push.mp hx with hx | rfl
        · exact hcl x hx
        · exact ⟨haNamed, huO⟩
      · rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | hx
        · exact ⟨haNamed, huO⟩
        · exact hcs x hx
    · rename_i hNotUa
      have hSatA : ¬ Entails datatypeMap o [.subClassOf (.named a) (.named nothing)] := by
        intro huO
        exact hNotUa ((hUnsat a).mpr ⟨haMod, haUnsatIff.mp huO⟩)
      have hSupsExact : ∀ b ∈ namedClasses,
          Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
          b ∈ addThingIfNamed hasThing (subMap.getD a #[]) := by
        intro b hbNamed
        rw [mem_addThingIfNamed_iff]
        by_cases hbTop : b = thing
        · subst hbTop
          exact ⟨fun _ => .inr ⟨hThing.mpr hbNamed, rfl⟩, fun _ => entails_thing o a⟩
        · cases hbSig : sigB.hasCls b with
          | true =>
            have hbMod : b ∈ modClasses := (hModMem b).mpr ⟨hbNamed, hbSig⟩
            have hSubIff :
                Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
                Entails datatypeMap modB [.subClassOf (.named a) (.named b)] :=
              hv.entails_iff_of_signature fun q hq => by
                simp only [List.mem_singleton] at hq; subst hq
                exact subClass_axiomSig_subset (.inl haSig) (.inl hbSig)
            rw [hSubIff, hSub a b]
            constructor
            · intro he; exact .inl ⟨haMod, hbMod, he⟩
            · rintro (⟨_, _, he⟩ | ⟨_, heq⟩)
              · exact he
              · exact absurd heq hbTop
          | false =>
            have hNotEnt := not_entails_sub_of_absent_sig hv haSig hSatA hbSig hbTop
            constructor
            · intro he; exact absurd he hNotEnt
            · rintro (hmem | ⟨_, heq⟩)
              · have hbMod := ((hSub a b).mp hmem).2.1
                exact absurd ((hModMem b).mp hbMod).2 (by simp [hbSig])
              · exact absurd heq hbTop
      have hSupsSound : ∀ b ∈ addThingIfNamed hasThing (subMap.getD a #[]),
          b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)] := by
        intro b hb
        rw [mem_addThingIfNamed_iff] at hb
        rcases hb with hsub | ⟨ht, rfl⟩
        · obtain ⟨_, hbMod, heMod⟩ := (hSub a b).mp hsub
          obtain ⟨hbNamed, hbSig⟩ := (hModMem b).mp hbMod
          have hSubIff :
              Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔
              Entails datatypeMap modB [.subClassOf (.named a) (.named b)] :=
            hv.entails_iff_of_signature fun q hq => by
              simp only [List.mem_singleton] at hq; subst hq
              exact subClass_axiomSig_subset (.inl haSig) (.inl hbSig)
          exact ⟨hbNamed, hSubIff.mpr heMod⟩
        · exact ⟨hThing.mp ht, entails_thing o a⟩
      obtain ⟨hcl, hcs, hks, hnc, hcon⟩ := hAcc
      refine ⟨hcl, hcs, fun x b hb => ?_, fun x hx => ?_, hcon⟩
      · rw [Std.HashMap.getD_insert] at hb
        by_cases hax : a = x
        · subst hax
          simp only [beq_self_eq_true, ↓reduceIte] at hb
          exact hSupsSound b hb
        · have hne : (a == x) = false := beq_false_of_ne hax
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hb
          exact hks x b hb
      · rw [Std.HashSet.mem_insert] at hx
        rcases hx with heq | hx
        · have hax : a = x := beq_iff_eq.mp heq
          subst hax
          refine ⟨haNamed, hSatA, fun b hbNamed => ?_⟩
          rw [Std.HashMap.getD_insert, beq_self_eq_true, ite_eq_left rfl]
          exact hSupsExact b hbNamed
        · have hax : a ≠ x := by
            rintro rfl
            exact absurd (Std.HashSet.contains_iff_mem.mpr hx) (by simp [hNotNC])
          have hne : (a == x) = false := beq_false_of_ne hax
          obtain ⟨hxNamed, hxSat, hxSub⟩ := hnc x hx
          refine ⟨hxNamed, hxSat, fun b hbNamed => ?_⟩
          rw [Std.HashMap.getD_insert, hne, ite_eq_right Bool.false_ne_true]
          exact hxSub b hbNamed

private theorem absorbModPart_sound {o modB : Ontology} {seed sigB : Sig}
    {namedClasses modClasses : List IRI} {hasThing : Bool} {h : ClassHierarchy} {acc : ModAcc}
    (hv : ValidBotModule o seed modB sigB)
    (hThing : hasThing = true ↔ thing ∈ namedClasses)
    (hModMem : ∀ c, c ∈ modClasses ↔ c ∈ namedClasses ∧ sigB.hasCls c = true)
    (hSatMod : Satisfiable datatypeMap modB)
    (hUnsatH : ∀ c, c ∈ h.unsatisfiable ↔
      c ∈ modClasses ∧ Entails datatypeMap modB [.subClassOf (.named c) (.named nothing)])
    (hSubH : ∀ x y, (x, y) ∈ h.subsumptions ↔
      x ∈ modClasses ∧ y ∈ modClasses ∧ Entails datatypeMap modB [.subClassOf (.named x) (.named y)])
    (hAcc : ModAccSound o namedClasses acc) :
    ModAccSound o namedClasses (absorbModPart hasThing h modClasses acc) := by
  unfold absorbModPart
  have hUnsat : ∀ c, (h.unsatisfiable.foldl (·.insert ·) ({} : Std.HashSet IRI)).contains c = true ↔
      c ∈ modClasses ∧ Entails datatypeMap modB [.subClassOf (.named c) (.named nothing)] := by
    intro c; rw [mem_unsatSet_iff, hUnsatH]
  have hSub : ∀ x y, y ∈ (groupModSubs h.subsumptions).getD x #[] ↔
      x ∈ modClasses ∧ y ∈ modClasses ∧ Entails datatypeMap modB [.subClassOf (.named x) (.named y)] := by
    intro x y; rw [mem_groupModSubs_iff, hSubH]
  have hfold : ∀ (xs : List IRI) (acc0 : ModAcc),
      (∀ a ∈ xs, a ∈ modClasses) →
      ModAccSound o namedClasses acc0 →
      ModAccSound o namedClasses
        (xs.foldl (absorbModClass hasThing (h.unsatisfiable.foldl (·.insert ·) {}) (groupModSubs h.subsumptions)) acc0) := by
    intro xs
    induction xs with
    | nil => intro acc0 _ h0; exact h0
    | cons x xs ih =>
      intro acc0 hxs h0
      rw [List.foldl_cons]
      exact ih _ (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
        (absorbModClass_sound hv hThing hModMem hUnsat hSub h0 (hxs x (List.mem_cons_self ..)))
  obtain ⟨hcl, hcs, hks, hnc, _⟩ := hfold modClasses acc (fun _ ha => ha) hAcc
  exact ⟨hcl, hcs, hks, hnc, fun _ => hv.sat_iff.mpr hSatMod⟩

private theorem solveModParts_sound {o : Ontology} {idx : LocalityIndex}
    {namedClasses : List IRI} {namedClassSet : Std.HashSet IRI} {hasThing : Bool}
    {emptyLen numWorkers : Nat} {params : CoupledParams} {useBinAbs useNomAbs : Bool}
    (hSet : ∀ c, namedClassSet.contains c = true ↔ c ∈ namedClasses)
    (hThing : hasThing = true ↔ thing ∈ namedClasses) :
    ∀ (fuel : Nat) (pending : List (List IRI)) (acc : ModAcc),
      ModAccSound o namedClasses acc →
      match solveModParts o idx namedClasses namedClassSet hasThing emptyLen numWorkers params
          useBinAbs useNomAbs fuel pending acc with
      | .inl () => ¬ Satisfiable datatypeMap o
      | .inr acc' => ModAccSound o namedClasses acc' := by
  intro fuel
  induction fuel with
  | zero => intro pending acc hAcc; exact hAcc
  | succ fuel ih =>
    intro pending acc hAcc
    cases pending with
    | nil => exact hAcc
    | cons batch rest =>
      unfold solveModParts
      dsimp only
      by_cases hEmpty : (batch.filter fun c => !acc.clashedSet.contains c && !acc.nonCritical.contains c).isEmpty = true
      · rw [ite_eq_left hEmpty]
        exact ih rest acc hAcc
      · rw [ite_eq_right hEmpty]
        let todo := batch.filter fun c => !acc.clashedSet.contains c && !acc.nonCritical.contains c
        let ms := extractBotModuleWithIndex idx o { cls := todo, obj := [], data := [] }
        let modClasses := modNamedClasses namedClassSet ms.2.cls
        by_cases hFull : (ms.1.length ≥ o.length && modClasses.length ≥ namedClasses.length) = true
        · rw [ite_eq_left hFull]
          by_cases hSplit : (todo.length > 1 && ms.1.length > emptyLen) = true
          · rw [ite_eq_left hSplit]; exact ih _ acc hAcc
          · rw [ite_eq_right hSplit]; exact ih rest acc hAcc
        · rw [ite_eq_right hFull]
          simp only [Observability.timed_eq]
          cases hcls : classifyCoupled ms.1 modClasses numWorkers params useBinAbs useNomAbs with
          | none =>
            dsimp only
            by_cases hMin : (emptyLen > 0 && ms.1.length ≤ emptyLen) = true
            · rw [ite_eq_left hMin]; exact hAcc
            · rw [ite_eq_right hMin]
              by_cases hSplit : todo.length > 1
              · rw [ite_eq_left hSplit]; exact ih _ acc hAcc
              · rw [ite_eq_right hSplit]; exact ih rest acc hAcc
          | some h =>
            have hv := extractBotModuleWithIndex_valid idx o { cls := todo, obj := [], data := [] }
            obtain ⟨hInc, hCon⟩ := classifyCoupled_sound_complete hcls
            cases hc : h.consistent with
            | false =>
              simp only [hc, Bool.not_false, ↓reduceIte]
              intro hsat
              exact hInc hc (hv.sat_iff.mp hsat)
            | true =>
              simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hSatMod, hUnsatH, hSubH⟩ := hCon hc
              have hModMem : ∀ c, c ∈ modClasses ↔ c ∈ namedClasses ∧ ms.2.hasCls c = true := by
                intro c
                change c ∈ modNamedClasses namedClassSet ms.2.cls ↔ _
                rw [mem_modNamedClasses_iff, hSet]
                simp [Sig.hasCls]
              exact ih rest _ (absorbModPart_sound hv hThing hModMem hSatMod hUnsatH hSubH hAcc)

theorem classifyCoupledModular_sound {o : Ontology} {namedClasses : List IRI} {numWorkers : Nat}
    {params : CoupledParams} {useBinaryAbsorption : Bool} {useNominalAbsorption : Bool}
    {s : SatSeedResult}
    (hcls : classifyCoupledModular o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption = some s) :
    SatSeedSound o namedClasses s ∧
    ∀ h, s.pureHierarchy? = some h →
      (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
      (h.consistent = true →
        Satisfiable datatypeMap o ∧
        (∀ c, c ∈ h.unsatisfiable ↔
          c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
        (∀ a b, (a, b) ∈ h.subsumptions ↔
          a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  unfold classifyCoupledModular at hcls
  dsimp only at hcls
  split at hcls
  · cases hcls
  · split at hcls
    · rename_i hEmpty
      have hNC : namedClasses = [] := List.isEmpty_iff.mp hEmpty
      subst hNC
      split at hcls
      · obtain ⟨h, hh, rfl⟩ := Option.map_eq_some_iff.mp hcls
        have hv := extractBotModuleWithIndex_valid (LocalityIndex.build o) o Sig.empty
        obtain ⟨hInc, hCon⟩ := classifyCoupled_sound_complete hh
        refine ⟨⟨fun _ h => by simp at h, fun _ _ h => by simp at h,
          fun _ => ⟨fun _ h => by simp at h, fun h => by simp at h⟩⟩, fun h' hh' => ?_⟩
        injection hh' with hEq
        subst hEq
        refine ⟨fun hf hsat => hInc hf (hv.sat_iff.mp hsat), fun ht => ?_⟩
        obtain ⟨hSatM, hUn, hSub⟩ := hCon ht
        refine ⟨hv.sat_iff.mpr hSatM, fun c => ?_, fun a b => ?_⟩
        · rw [hUn]; simp
        · rw [hSub]; simp
      · cases hcls
    · have hSet : ∀ c, (buildSignatureSet namedClasses).contains c = true ↔ c ∈ namedClasses :=
        mem_buildSignatureSet_iff namedClasses
      have hThing : (buildSignatureSet namedClasses).contains thing = true ↔ thing ∈ namedClasses :=
        hSet thing
      have hSolve := solveModParts_sound (o := o) (idx := LocalityIndex.build o)
        (emptyLen := (extractBotModuleWithIndex (LocalityIndex.build o) o Sig.empty).1.length)
        (numWorkers := numWorkers) (params := params)
        (useBinAbs := useBinaryAbsorption) (useNomAbs := useNominalAbsorption)
        hSet hThing (namedClasses.length * 4 + 4)
        (splitBatches (if namedClasses.length ≤ 16 then max 1 (namedClasses.length / 2)
          else max 1 (min 256 (namedClasses.length / 8))) namedClasses)
        {} (modAccSound_empty o namedClasses)
      cases hres : solveModParts o (LocalityIndex.build o) namedClasses
          (buildSignatureSet namedClasses) ((buildSignatureSet namedClasses).contains thing)
          (extractBotModuleWithIndex (LocalityIndex.build o) o Sig.empty).1.length
          numWorkers params useBinaryAbsorption useNominalAbsorption
          (namedClasses.length * 4 + 4)
          (splitBatches (if namedClasses.length ≤ 16 then max 1 (namedClasses.length / 2)
            else max 1 (min 256 (namedClasses.length / 8))) namedClasses) {} with
      | inl u =>
        cases u
        rw [hres] at hcls hSolve
        simp only [Option.some.injEq] at hcls
        subst hcls
        refine ⟨⟨fun _ h => by simp at h, fun _ _ h => by simp at h,
          fun _ => ⟨fun _ h => by simp at h, fun h => by simp at h⟩⟩, fun h' hh' => ?_⟩
        injection hh' with hEq
        subst hEq
        exact ⟨fun _ => hSolve, fun hc => by cases hc⟩
      | inr acc =>
        rw [hres] at hcls hSolve
        dsimp only at hcls hSolve
        obtain ⟨hcl, hcs, hks, hnc, hcon⟩ := hSolve
        have hNonCritSat : acc.nonCritical.isEmpty = false → Satisfiable datatypeMap o := by
          intro hne
          exact Classical.byContradiction fun hUnsat => by
            have hEmptyNC : acc.nonCritical.isEmpty = true :=
              Std.HashSet.isEmpty_iff_forall_not_mem.mpr fun a ha =>
                (hnc a ha).2.1 (fun i hi => absurd ⟨i, hi⟩ hUnsat)
            simp [hEmptyNC] at hne
        have hSeedSound : SatSeedSound o namedClasses
            { pureHierarchy? := none, certified := true, clashed := acc.clashed,
              nonCritical := acc.nonCritical, knownSups := acc.knownSups, criticalCount := 0 } :=
          ⟨fun a ha => (hcl a ha).2, hks, fun _ => ⟨hnc, hNonCritSat⟩⟩
        split at hcls
        · rename_i hAll
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hAll
          obtain ⟨hAccCon, hCov⟩ := hAll
          simp only [Option.some.injEq] at hcls
          subst hcls
          refine ⟨hSeedSound, fun h' hh' => ?_⟩
          injection hh' with hEq
          subst hEq
          refine ⟨fun hc => by simp [buildHierarchy] at hc, fun _ => ?_⟩
          refine ⟨hcon hAccCon, fun c => ?_, fun a b => ?_⟩
          · simp only [buildHierarchy, List.mem_filter]
            constructor
            · rintro ⟨hcNamed, hclC⟩
              exact ⟨hcNamed, (hcs c hclC).2⟩
            · rintro ⟨hcNamed, huC⟩
              refine ⟨hcNamed, ?_⟩
              rcases hCov c hcNamed with hclC | hncC
              · exact hclC
              · exact absurd huC (hnc c (Std.HashSet.contains_iff_mem.mp hncC)).2.1
          · rw [mem_buildHierarchy]
            constructor
            · rintro ⟨x, hx, hmem⟩
              split at hmem
              · rename_i hclX
                obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
                cases heq
                exact ⟨hx, hy, entails_of_unsat o (hcs a hclX).2⟩
              · obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
                cases heq
                obtain ⟨hbNamed, he⟩ := hks a b (Array.mem_toList_iff.mp hy)
                exact ⟨hx, hbNamed, he⟩
            · rintro ⟨haNamed, hbNamed, he⟩
              refine ⟨a, haNamed, ?_⟩
              by_cases hclA : acc.clashedSet.contains a = true
              · rw [ite_eq_left hclA]
                exact List.mem_map.mpr ⟨b, hbNamed, rfl⟩
              · rw [ite_eq_right hclA]
                have hncA : a ∈ acc.nonCritical := by
                  rcases hCov a haNamed with h1 | h2
                  · exact absurd h1 hclA
                  · exact Std.HashSet.contains_iff_mem.mp h2
                have hbMem := ((hnc a hncA).2.2 b hbNamed).mp he
                exact List.mem_map.mpr ⟨b, Array.mem_toList_iff.mpr hbMem, rfl⟩
        · split at hcls
          · simp only [Option.some.injEq] at hcls
            subst hcls
            exact ⟨hSeedSound, fun _ hh => by cases hh⟩
          · cases hcls

theorem classifyCoupledOrModular_sound {o : Ontology} {namedClasses : List IRI} {numWorkers : Nat}
    {params : CoupledParams} {useBinaryAbsorption : Bool} {useNominalAbsorption : Bool}
    {s : SatSeedResult}
    (hcls : classifyCoupledOrModular o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption = some s) :
    SatSeedSound o namedClasses s ∧
    ∀ h, s.pureHierarchy? = some h →
      (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
      (h.consistent = true →
        Satisfiable datatypeMap o ∧
        (∀ c, c ∈ h.unsatisfiable ↔
          c ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
        (∀ a b, (a, b) ∈ h.subsumptions ↔
          a ∈ namedClasses ∧ b ∈ namedClasses ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  unfold classifyCoupledOrModular at hcls
  cases h1 : classifyCoupledOrSeed o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption with
  | some s1 =>
    rw [h1] at hcls
    injection hcls with hEq; subst hEq
    exact classifyCoupledOrSeed_sound h1
  | none =>
    rw [h1] at hcls
    simp only [Observability.gaveBack_eq, Bool.false_eq_true, ↓reduceIte, Observability.timed_eq] at hcls
    exact classifyCoupledModular_sound hcls

private theorem solveModParts_workers_eq (o : Ontology) (idx : LocalityIndex)
    (namedClasses : List IRI) (namedClassSet : Std.HashSet IRI) (hasThing : Bool)
    (emptyLen numWorkers : Nat) (params : CoupledParams) (useBinAbs useNomAbs : Bool) :
    ∀ (fuel : Nat) (pending : List (List IRI)) (acc : ModAcc),
      solveModParts o idx namedClasses namedClassSet hasThing emptyLen numWorkers params
        useBinAbs useNomAbs fuel pending acc =
      solveModParts o idx namedClasses namedClassSet hasThing emptyLen 1 params
        useBinAbs useNomAbs fuel pending acc := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro pending acc
    cases pending with
    | nil => rfl
    | cons batch rest =>
      unfold solveModParts
      simp only [Observability.timed_eq]
      split
      · exact ih rest acc
      · split
        · split <;> exact ih _ acc
        · rw [classifyCoupled_workers_eq _ _ numWorkers params useBinAbs useNomAbs]
          cases hc : classifyCoupled _ _ 1 params useBinAbs useNomAbs with
          | none =>
            simp only
            split
            · rfl
            · split <;> exact ih _ acc
          | some h =>
            simp only
            split
            · rfl
            · exact ih rest _

theorem classifyCoupledModular_workers_eq (o : Ontology) (namedClasses : List IRI)
    (numWorkers : Nat) (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) :
    classifyCoupledModular o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption =
      classifyCoupledModular o namedClasses 1 params useBinaryAbsorption useNominalAbsorption := by
  unfold classifyCoupledModular
  dsimp only
  split
  · rfl
  · split
    · split
      · rw [classifyCoupled_workers_eq _ _ numWorkers params useBinaryAbsorption useNominalAbsorption]
      · rfl
    · rw [solveModParts_workers_eq]
      split
      · rfl
      · split
        · simp only [buildHierarchy]
        · rfl

theorem classifyCoupledOrModular_workers_eq (o : Ontology) (namedClasses : List IRI)
    (numWorkers : Nat) (params : CoupledParams := {}) (useBinaryAbsorption : Bool := false)
    (useNominalAbsorption : Bool := false) :
    classifyCoupledOrModular o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption =
      classifyCoupledOrModular o namedClasses 1 params useBinaryAbsorption useNominalAbsorption := by
  unfold classifyCoupledOrModular
  simp only [Observability.gaveBack_eq, Bool.false_eq_true, ↓reduceIte, Observability.timed_eq]
  rw [classifyCoupledOrSeed_workers_eq o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption,
      classifyCoupledModular_workers_eq o namedClasses numWorkers params useBinaryAbsorption useNominalAbsorption]

end Sabrina.OWL2.Classifiers
