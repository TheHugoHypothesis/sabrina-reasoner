import Sabrina.Calculi.Tableau.SROIQD.ExactSubsumption
import Sabrina.Frontend.Preprocess.Locality
import Sabrina.Procedures.Classification.HierarchyBuild

/-! # Per-class exact classification

`classifyExact` classifies with the exact SROIQ(D) tableau alone, one class at a time and in
parallel. For a class `a` it works on the ⊥-module of `a`:

1. one query `a ⊑ ⊥` decides satisfiability, and its countermodel is kept;
2. a class outside the module's signature is not a subsumer (`not_entails_sub_of_absent`);
3. a candidate separated from `a` in a kept countermodel is not a subsumer (`exactSub_harvest`);
4. every remaining candidate is one `exactSub?` query, whose countermodel is kept as well.

Every step is proved, so `classifyExact_sound_complete` needs no certificate check. It is the
complete step behind the coupled classifier. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Datatypes (datatypeMap)

/-! ### Signature inclusion, decided -/

private def sigSubsetB (a b : Sig) : Bool :=
  a.cls.all b.hasCls && a.obj.all b.hasObj && a.data.all b.hasData

private theorem sigSubsetB_sound {a b : Sig} (h : sigSubsetB a b = true) : a.Subset b := by
  simp only [sigSubsetB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hc, ho⟩, hd⟩ := h
  exact ⟨fun c hcs => hc c (by simpa [Sig.hasCls] using hcs),
    fun r hrs => ho r (by simpa [Sig.hasObj] using hrs),
    fun d hds => hd d (by simpa [Sig.hasData] using hds)⟩

/-! ### Semantic facts -/

private theorem entails_sub_self (o : Ontology) (a : IRI) :
    Entails datatypeMap o [.subClassOf (.named a) (.named a)] := by
  intro i _
  refine satisfies_models fun q hq => ?_
  simp only [List.mem_singleton] at hq; subst hq
  exact fun _ hx => hx

private theorem entails_sub_of_unsat {o : Ontology} {a b : IRI}
    (hbot : Entails datatypeMap o [.subClassOf (.named a) (.named nothing)]) :
    Entails datatypeMap o [.subClassOf (.named a) (.named b)] := by
  intro i hmod
  obtain ⟨assign, hs⟩ := hbot i hmod
  have h0 := hs _ (List.mem_singleton.mpr rfl)
  refine satisfies_models fun q hq => ?_
  simp only [List.mem_singleton] at hq; subst hq
  intro x hx
  exact absurd (h0 x hx) ((i.withAnonymous assign).nothingExt x)

private def subAx (a b : IRI) : Axiom := .subClassOf (.named a) (.named b)

/-- On a module of `o`, a query inside the module's signature has the same answer as on `o`. -/
private theorem module_entails_iff {o mod : Ontology} {seed σ : Sig} {a b : IRI}
    (hv : ValidBotModule o seed mod σ) (hs : sigSubsetB (axiomSig (subAx a b)) σ = true) :
    Entails datatypeMap o [subAx a b] ↔ Entails datatypeMap mod [subAx a b] :=
  hv.entails_iff_of_signature fun q hq => by
    rw [List.mem_singleton.mp hq]; exact sigSubsetB_sound hs

/-! ### One class -/

/-- Countermodels kept for class `a`: each was returned by `exactSub?` on `a`'s module. -/
private def ModelsFrom (mod : Ontology) (ms : Array SROIQDModel) : Prop :=
  ∀ m ∈ ms, ∃ x y t, exactSub? mod x y = some (t, some m)

private def notSpecial (c : IRI) : Bool := c != thing && c != nothing

/-- The named subsumers of the satisfiable class `a` among `bs`. `mod`, `σ` is `a`'s module. -/
private def subsumersOf (idx : LocalityIndex) (o mod : Ontology) (σ : Sig) (a : IRI) :
    List IRI → Array SROIQDModel → Option (List IRI)
  | [], _ => some []
  | b :: bs, ms =>
    if b == a then (subsumersOf idx o mod σ a bs ms).map (b :: ·)
    else if b == nothing then subsumersOf idx o mod σ a bs ms
    else if !σ.hasCls b && b != thing then subsumersOf idx o mod σ a bs ms
    else if sigSubsetB (axiomSig (subAx a b)) σ then
      if notSpecial a && notSpecial b && ms.any (separatedAt · a b) then
        subsumersOf idx o mod σ a bs ms
      else
        match exactSub? mod a b with
        | none => none
        | some (true, _) => (subsumersOf idx o mod σ a bs ms).map (b :: ·)
        | some (false, m?) => subsumersOf idx o mod σ a bs (ms ++ m?.toArray)
    else
      match exactSub? (extractBotModuleWithIndex idx o (axiomSig (subAx a b))).1 a b with
      | none => none
      | some (t, _) =>
        if t then (subsumersOf idx o mod σ a bs ms).map (b :: ·) else subsumersOf idx o mod σ a bs ms

private theorem subsumersOf_spec (idx : LocalityIndex) (o : Ontology) (a : IRI)
    (hsat : ¬ Entails datatypeMap o [subAx a nothing]) :
    let mod := (extractBotModuleWithIndex idx o (exprSig (.named a))).1
    let σ := (extractBotModuleWithIndex idx o (exprSig (.named a))).2
    ∀ (bs : List IRI) (ms : Array SROIQDModel) (r : List IRI), ModelsFrom mod ms →
      subsumersOf idx o mod σ a bs ms = some r →
      ∀ b, b ∈ r ↔ b ∈ bs ∧ Entails datatypeMap o [subAx a b] := by
  intro mod σ bs
  have hv : ValidBotModule o (exprSig (.named a)) mod σ := extractBotModuleWithIndex_valid idx o _
  induction bs with
  | nil => intro ms r _ h b; simp [subsumersOf] at h; subst h; simp
  | cons b bs ih =>
    intro ms r hms h x
    -- `keep`/`drop` close the two shapes of the recursive call
    have keep : ∀ r', subsumersOf idx o mod σ a bs ms = some r' → r = b :: r' →
        Entails datatypeMap o [subAx a b] → (x ∈ r ↔ x ∈ b :: bs ∧ Entails datatypeMap o [subAx a x]) := by
      intro r' hr' hr hb
      subst hr
      rw [List.mem_cons, ih ms r' hms hr' x, List.mem_cons]
      constructor
      · rintro (rfl | ⟨hx, he⟩); exact ⟨Or.inl rfl, hb⟩; exact ⟨Or.inr hx, he⟩
      · rintro ⟨rfl | hx, he⟩; exact Or.inl rfl; exact Or.inr ⟨hx, he⟩
    have drop : ∀ ms', ModelsFrom mod ms' → subsumersOf idx o mod σ a bs ms' = some r →
        ¬ Entails datatypeMap o [subAx a b] → (x ∈ r ↔ x ∈ b :: bs ∧ Entails datatypeMap o [subAx a x]) := by
      intro ms' hms' hr hb
      rw [ih ms' r hms' hr x, List.mem_cons]
      constructor
      · rintro ⟨hx, he⟩; exact ⟨Or.inr hx, he⟩
      · rintro ⟨rfl | hx, he⟩; exact absurd he hb; exact ⟨hx, he⟩
    simp only [subsumersOf] at h
    by_cases hba : (b == a) = true
    · simp only [hba, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      exact keep r' hr' rfl (by rw [beq_iff_eq.mp hba]; exact entails_sub_self o a)
    simp only [hba, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbN : (b == nothing) = true
    · simp only [hbN, ↓reduceIte] at h
      exact drop ms hms h (by rw [beq_iff_eq.mp hbN]; exact hsat)
    simp only [hbN, Bool.false_eq_true, ↓reduceIte] at h
    by_cases habs : (!σ.hasCls b && b != thing) = true
    · simp only [habs, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at habs
      exact drop ms hms h (hv.not_entails_sub_of_absent hsat habs.1 habs.2)
    simp only [habs, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hss : sigSubsetB (axiomSig (subAx a b)) σ = true
    · simp only [hss, ↓reduceIte] at h
      have hlift := module_entails_iff hv hss
      by_cases hsep : (notSpecial a && notSpecial b && ms.any (separatedAt · a b)) = true
      · simp only [hsep, ↓reduceIte] at h
        simp only [notSpecial, Bool.and_eq_true, bne_iff_ne, ne_eq, Array.any_eq_true] at hsep
        obtain ⟨⟨⟨haT, haN⟩, ⟨hbT, hbN'⟩⟩, ⟨i, hi, hsepm⟩⟩ := hsep
        obtain ⟨x0, y0, t0, hex⟩ := hms ms[i] (Array.getElem_mem hi)
        exact drop ms hms h fun he => exactSub_harvest hex hsepm haT haN hbT hbN' (hlift.mp he)
      · simp only [hsep, Bool.false_eq_true, ↓reduceIte] at h
        cases hq : exactSub? mod a b with
        | none => rw [hq] at h; cases h
        | some res =>
          rcases res with ⟨t, m?⟩
          have hiff := (exactSub_iff hq).trans hlift.symm
          rw [hq] at h
          cases t with
          | true =>
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨r', hr', rfl⟩ := h
            exact keep r' hr' rfl (hiff.mp rfl)
          | false =>
            simp only at h
            have hms' : ModelsFrom mod (ms ++ m?.toArray) := by
              intro m hm
              rcases Array.mem_append.mp hm with hm | hm
              · exact hms m hm
              · cases m? with
                | none => simp at hm
                | some m0 =>
                  simp only [Option.toArray_some, Array.mem_singleton] at hm
                  subst hm; exact ⟨a, b, false, hq⟩
            exact drop _ hms' h fun he => Bool.noConfusion (hiff.mpr he)
    · simp only [hss, Bool.false_eq_true, ↓reduceIte] at h
      have hlift : Entails datatypeMap o [subAx a b] ↔
          Entails datatypeMap (extractBotModuleWithIndex idx o (axiomSig (subAx a b))).1 [subAx a b] :=
        extractBotModuleWithIndex_entails_iff idx o _ _ fun q hq => by
          rw [List.mem_singleton.mp hq]; exact Sig.Subset.refl _
      cases hq : exactSub? (extractBotModuleWithIndex idx o (axiomSig (subAx a b))).1 a b with
      | none => rw [hq] at h; cases h
      | some res =>
        rcases res with ⟨t, m?⟩
        have hiff := (exactSub_iff hq).trans hlift.symm
        rw [hq] at h
        cases t with
        | true =>
          simp only [↓reduceIte, Option.map_eq_some_iff] at h
          obtain ⟨r', hr', rfl⟩ := h
          exact keep r' hr' rfl (hiff.mp rfl)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact drop ms hms h fun he => Bool.noConfusion (hiff.mpr he)

/-- Is `a` unsatisfiable? Decided on `a`'s module when the query fits its signature (the
    countermodel is then kept), otherwise on the query's own module. -/
private def unsatQuery (idx : LocalityIndex) (o : Ontology) (a : IRI) :
    Option (Bool × Option SROIQDModel) :=
  if sigSubsetB (axiomSig (subAx a nothing)) (extractBotModuleWithIndex idx o (exprSig (.named a))).2 then
    exactSub? (extractBotModuleWithIndex idx o (exprSig (.named a))).1 a nothing
  else (exactSub? (extractBotModuleWithIndex idx o (axiomSig (subAx a nothing))).1 a nothing).map
    fun r => (r.1, none)

private theorem unsatQuery_spec {idx : LocalityIndex} {o : Ontology} {a : IRI} {t : Bool}
    {m? : Option SROIQDModel} (h : unsatQuery idx o a = some (t, m?)) :
    (t = true ↔ Entails datatypeMap o [subAx a nothing]) ∧
    ModelsFrom (extractBotModuleWithIndex idx o (exprSig (.named a))).1 m?.toArray := by
  have hv : ValidBotModule o (exprSig (.named a)) (extractBotModuleWithIndex idx o (exprSig (.named a))).1
      (extractBotModuleWithIndex idx o (exprSig (.named a))).2 := extractBotModuleWithIndex_valid idx o _
  unfold unsatQuery at h
  split at h
  · rename_i hss
    refine ⟨(exactSub_iff h).trans (module_entails_iff hv hss).symm, fun m hm => ?_⟩
    cases m? with
    | none => simp at hm
    | some m0 =>
      simp only [Option.toArray_some, Array.mem_singleton] at hm
      subst hm; exact ⟨a, nothing, t, h⟩
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨t', m0?⟩, hq, rfl, rfl⟩ := h
    have hlift : Entails datatypeMap o [subAx a nothing] ↔
        Entails datatypeMap (extractBotModuleWithIndex idx o (axiomSig (subAx a nothing))).1 [subAx a nothing] :=
      extractBotModuleWithIndex_entails_iff idx o _ _ fun q hq => by
        rw [List.mem_singleton.mp hq]; exact Sig.Subset.refl _
    exact ⟨(exactSub_iff hq).trans hlift.symm, fun m hm => by simp at hm⟩

/-- Facts about one class: whether it is unsatisfiable, and otherwise its named subsumers. -/
def classFactsExact (idx : LocalityIndex) (o : Ontology) (named : List IRI) (a : IRI) :
    Option (Bool × List IRI) :=
  match unsatQuery idx o a with
  | none => none
  | some (true, _) => some (true, [])
  | some (false, m?) =>
    (subsumersOf idx o (extractBotModuleWithIndex idx o (exprSig (.named a))).1
      (extractBotModuleWithIndex idx o (exprSig (.named a))).2 a named m?.toArray).map (false, ·)

theorem classFactsExact_spec {idx : LocalityIndex} {o : Ontology} {named : List IRI} {a : IRI}
    {u : Bool} {subs : List IRI} (h : classFactsExact idx o named a = some (u, subs)) :
    (u = true ↔ Entails datatypeMap o [.subClassOf (.named a) (.named nothing)]) ∧
    (u = false → ∀ b, b ∈ subs ↔ b ∈ named ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)]) := by
  unfold classFactsExact at h
  cases hq : unsatQuery idx o a with
  | none => rw [hq] at h; cases h
  | some res =>
    rcases res with ⟨t, m?⟩
    obtain ⟨hiff, hms⟩ := unsatQuery_spec hq
    rw [hq] at h
    cases t with
    | true =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨fun _ => hiff.mp rfl, fun _ => rfl⟩, fun hc => nomatch hc⟩
    | false =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r, hr, rfl, rfl⟩ := h
      have hsat : ¬ Entails datatypeMap o [subAx a nothing] := fun he => Bool.noConfusion (hiff.mpr he)
      exact ⟨⟨(fun hc => nomatch hc), fun he => absurd he hsat⟩,
        fun _ b => subsumersOf_spec idx o a hsat named m?.toArray r hms hr b⟩

/-! ### The classifier -/

private def factsTable (facts : List (IRI × Option (Bool × List IRI))) :
    Std.HashMap IRI (Bool × List IRI) :=
  facts.foldl (init := {}) fun m af =>
    match af.2 with
    | some v => m.insert af.1 v
    | none => m

private theorem factsTable_get (f : IRI → Option (Bool × List IRI)) (xs : List IRI) {a : IRI}
    {v : Bool × List IRI} (ha : a ∈ xs) (hf : f a = some v) :
    (factsTable (xs.map fun x => (x, f x)))[a]? = some v := by
  unfold factsTable
  suffices ∀ (ys : List IRI) (init : Std.HashMap IRI (Bool × List IRI)),
      (init[a]? = some v ∨ a ∈ ys) →
      ((ys.map fun x => (x, f x)).foldl (init := init) fun m af =>
        match af.2 with | some v => m.insert af.1 v | none => m)[a]? = some v from
    this xs {} (.inr ha)
  intro ys
  induction ys with
  | nil => intro init h; simpa using h
  | cons y ys ih =>
    intro init h
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    by_cases hya : y = a
    · subst hya
      left
      simp only [hf, Std.HashMap.getElem?_insert_self]
    · rcases h with h | h
      · left
        cases hfy : f y with
        | none => simpa using h
        | some w => rw [Std.HashMap.getElem?_insert]; simp [hya, h]
      · rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hya
        · exact .inr h

/-- Classify `o` with the exact tableau alone, class by class in parallel. -/
def classifyExact (o : Ontology) (named : List IRI) (numWorkers : Nat := 8) : Option ClassHierarchy :=
  let idx := LocalityIndex.build o
  match exactSat? (extractBotModuleWithIndex idx o Sig.empty).1 with
  | none => none
  | some false =>
    some { consistent := false, classes := named, unsatisfiable := named,
           subsumptions := [], equivalences := [], directParents := [] }
  | some true =>
    let facts := mapParallel numWorkers (fun a => (a, classFactsExact idx o named a)) named
    if facts.all (·.2.isSome) then
      let tbl := factsTable facts
      let isUnsat := fun a => (tbl[a]?.map (·.1)).getD false
      let subsOf := fun a => ((tbl[a]?.map (·.2)).getD []).toArray
      some (buildHierarchy named isUnsat subsOf numWorkers)
    else none

theorem classifyExact_sound_complete {o : Ontology} {named : List IRI} {numWorkers : Nat}
    {h : ClassHierarchy} (hcls : classifyExact o named numWorkers = some h) :
    (h.consistent = false → ¬ Satisfiable datatypeMap o) ∧
    (h.consistent = true →
      Satisfiable datatypeMap o ∧
      (∀ c, c ∈ h.unsatisfiable ↔
        c ∈ named ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔
        a ∈ named ∧ b ∈ named ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)])) := by
  unfold classifyExact at hcls
  dsimp only at hcls
  have hsat0 : Satisfiable datatypeMap o ↔
      Satisfiable datatypeMap (extractBotModuleWithIndex (LocalityIndex.build o) o Sig.empty).1 :=
    extractBotModuleWithIndex_sat_iff _ o _
  split at hcls
  · cases hcls
  · rename_i hc
    cases hcls
    exact ⟨fun _ hs => Bool.noConfusion ((exactSat_iff hc).mpr (hsat0.mp hs)), fun h => nomatch h⟩
  · rename_i hc
    have hSat : Satisfiable datatypeMap o := hsat0.mpr ((exactSat_iff hc).mp rfl)
    rw [mapParallel_eq] at hcls
    split at hcls
    · rename_i hall
      cases hcls
      -- every class has facts, and the table returns them
      have hfacts : ∀ a ∈ named, ∃ v, classFactsExact (LocalityIndex.build o) o named a = some v ∧
          (factsTable (named.map fun x => (x, classFactsExact (LocalityIndex.build o) o named x)))[a]? = some v := by
        intro a ha
        have h1 := List.all_eq_true.mp hall _ (List.mem_map_of_mem ha)
        cases hf : classFactsExact (LocalityIndex.build o) o named a with
        | none => rw [hf] at h1; cases h1
        | some v => exact ⟨v, rfl, factsTable_get _ named ha hf⟩
      refine ⟨(fun hc' => nomatch hc'), fun _ => ⟨hSat, fun c => ?_, fun a b => ?_⟩⟩
      · simp only [buildHierarchy, List.mem_filter]
        constructor
        · rintro ⟨hc, hu⟩
          obtain ⟨⟨u, subs⟩, hf, ht⟩ := hfacts c hc
          rw [ht] at hu
          exact ⟨hc, (classFactsExact_spec hf).1.mp hu⟩
        · rintro ⟨hc, he⟩
          obtain ⟨⟨u, subs⟩, hf, ht⟩ := hfacts c hc
          rw [ht]
          exact ⟨hc, (classFactsExact_spec hf).1.mpr he⟩
      · simp only [buildHierarchy, List.mem_flatMap]
        constructor
        · rintro ⟨a', ha', hmem⟩
          obtain ⟨⟨u, subs⟩, hf, ht⟩ := hfacts a' ha'
          have hspec := classFactsExact_spec hf
          simp only [ht, Option.map_some, Option.getD_some] at hmem
          cases u with
          | true =>
            simp only [↓reduceIte, List.mem_map, Prod.mk.injEq] at hmem
            obtain ⟨b', hb', rfl, rfl⟩ := hmem
            exact ⟨ha', hb', entails_sub_of_unsat (hspec.1.mp rfl)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq] at hmem
            obtain ⟨b', hb', rfl, rfl⟩ := hmem
            obtain ⟨hbn, he⟩ := (hspec.2 rfl b').mp hb'
            exact ⟨ha', hbn, he⟩
        · rintro ⟨ha, hb, he⟩
          obtain ⟨⟨u, subs⟩, hf, ht⟩ := hfacts a ha
          have hspec := classFactsExact_spec hf
          refine ⟨a, ha, ?_⟩
          simp only [ht, Option.map_some, Option.getD_some]
          cases u with
          | true => simp only [↓reduceIte, List.mem_map, Prod.mk.injEq]; exact ⟨b, by simp [hb]⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map, Prod.mk.injEq]
            exact ⟨b, by simp [(hspec.2 rfl b).mpr ⟨hb, he⟩]⟩
    · cases hcls

end Sabrina.OWL2.Classifiers
