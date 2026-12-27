import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Semantics.OWL2.QueryEntailment
import Proofs.Frontend.Preprocess.Normalize
import Proofs.Frontend.Preprocess.Locality

/-! Normalization preservation from an ontology to its ⊥-locality modules and to
    a module with a named-class subsumption witness axiom prepended. -/

namespace Sabrina.OWL2.Normalize

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Datatypes (supportedDatatype)
open Sabrina.OWL2.SROIQD.Termination.ExactQuery (existsWitnessAxiom)

/-! ### 1. Field-wise subset relation between normalized `Problem`s -/

/-- `p₁` is field-wise contained in `p₂` on all fields read by `AcyclicOWL2DLInput`. -/
structure ProblemFieldSubset (p₁ p₂ : Problem) : Prop where
  root : p₁.root = p₂.root
  tbox : ∀ q ∈ p₁.tbox, q ∈ p₂.tbox
  rules : ∀ rs ∈ p₁.rules, rs ∈ p₂.rules
  chains : ∀ c ∈ p₁.chains, c ∈ p₂.chains
  irreflexive : ∀ r ∈ p₁.chars.irreflexive, r ∈ p₂.chars.irreflexive
  asymmetric : ∀ r ∈ p₁.chars.asymmetric, r ∈ p₂.chars.asymmetric
  disjoint : ∀ rs ∈ p₁.chars.disjoint, rs ∈ p₂.chars.disjoint
  dataRanges : ∀ rd ∈ p₁.dataRanges, rd ∈ p₂.dataRanges
  keys : ∀ k ∈ p₁.keys, k ∈ p₂.keys
  classAssertions : ∀ ac ∈ p₁.classAssertions, ac ∈ p₂.classAssertions
  dataAssertions : ∀ dal ∈ p₁.dataAssertions, dal ∈ p₂.dataAssertions
  negDataAssertions : ∀ dal ∈ p₁.negDataAssertions, dal ∈ p₂.negDataAssertions

/-! ### 2. `collectDefs` and `unfoldOntology` on ⊥-locality modules -/

private def isDefFor (d : IRI) : Axiom → Bool
  | .datatypeDefinition d' _ => d' == d
  | _ => false

private theorem nodup_length_le_of_subset' {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, l₂, hnd, hsub => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ rest, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (h : x = a) => hna (h ▸ hx))).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have hle := nodup_length_le_of_subset' hnd' hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem lookup_isSome_iff_mem_keys {defs : DatatypeDefs} {d : IRI} :
    (defs.lookup d).isSome = true ↔ d ∈ defs.map Prod.fst := by
  induction defs with
  | nil => simp [List.lookup]
  | cons kv rest ih =>
    simp only [List.lookup, List.map_cons, List.mem_cons]
    by_cases h : d = kv.1
    · subst h; simp
    · have hb : (d == kv.1) = false := beq_false_of_ne h
      simp [hb, h, ih]

private theorem collectDefs_facts {o : Ontology} {defs : DatatypeDefs}
    (h : collectDefs o = some defs) :
    (∀ d body, .datatypeDefinition d body ∈ o →
      d ≠ literalDatatype ∧ supportedDatatype d = false) ∧
    (∀ d, o.countP (isDefFor d) ≤ 1) ∧
    (defs.map Prod.fst).Nodup ∧
    (∀ d body, defs.lookup d = some body ↔ .datatypeDefinition d body ∈ o) := by
  induction o generalizing defs with
  | nil =>
    simp only [collectDefs, Option.some.injEq] at h
    subst h
    exact ⟨(fun _ _ hm => nomatch hm), (fun _ => Nat.zero_le _), List.nodup_nil,
      fun _ _ => by simp [List.lookup]⟩
  | cons ax tail ih =>
    cases ax with
    | datatypeDefinition d' b' =>
      simp only [collectDefs] at h
      split at h
      · cases h
      · rename_i hnot
        obtain ⟨tailDefs, ht, h2⟩ := Option.bind_eq_some_iff.mp h
        split at h2
        · cases h2
        · rename_i hdup
          simp only [Option.some.injEq] at h2
          subst h2
          obtain ⟨hvalid, hcnt, hnd, hmem⟩ := ih ht
          have hnot' : d' ≠ literalDatatype ∧ supportedDatatype d' = false := by
            simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hnot
            exact hnot
          have hdupNone : tailDefs.lookup d' = none := by
            cases hl : tailDefs.lookup d' with
            | none => rfl
            | some _ => simp [hl] at hdup
          have hnotInTail : ∀ b, .datatypeDefinition d' b ∉ tail := fun b hm => by
            have := (hmem d' b).mpr hm
            rw [hdupNone] at this
            cases this
          have hcntTailZero : tail.countP (isDefFor d') = 0 := by
            rw [List.countP_eq_zero]
            intro a ha
            cases a with
            | datatypeDefinition d'' b'' =>
              simp only [isDefFor, beq_iff_eq]
              intro heq
              subst heq
              exact hnotInTail b'' ha
            | _ => simp [isDefFor]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro d body hm
            rcases List.mem_cons.mp hm with heq | hm'
            · cases heq; exact hnot'
            · exact hvalid d body hm'
          · intro d
            simp only [List.countP_cons, isDefFor]
            by_cases hdd : d' = d
            · subst hdd
              simp [hcntTailZero]
            · have hb : (d' == d) = false := beq_false_of_ne hdd
              simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact hcnt d
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, hnd⟩
            have := lookup_isSome_iff_mem_keys.mpr hm
            rw [hdupNone] at this
            cases this
          · intro d body
            simp only [List.lookup, List.mem_cons]
            by_cases hdd : d = d'
            · subst hdd
              simp only [beq_self_eq_true, Option.some.injEq, Axiom.datatypeDefinition.injEq,
                true_and]
              constructor
              · intro heq; exact Or.inl heq.symm
              · rintro (heq | hm)
                · exact heq.symm
                · exact (hnotInTail body hm).elim
            · have hb : (d == d') = false := beq_false_of_ne hdd
              simp only [hb, Axiom.datatypeDefinition.injEq]
              constructor
              · intro hl; exact Or.inr ((hmem d body).mp hl)
              · rintro (⟨heq, _⟩ | hm)
                · exact (hdd heq).elim
                · exact (hmem d body).mpr hm
    | _ =>
      obtain ⟨hvalid, hcnt, hnd, hmem⟩ := ih h
      refine ⟨fun d body hm =>
          hvalid d body ((List.mem_cons.mp hm).resolve_left fun he => by cases he),
        fun d => by simpa [List.countP_cons, isDefFor] using hcnt d,
        hnd, fun d body => ?_⟩
      rw [hmem d body]
      simp

private theorem collectDefs_exists_of_bounds {M : Ontology}
    (hvalid : ∀ d body, .datatypeDefinition d body ∈ M →
      d ≠ literalDatatype ∧ supportedDatatype d = false)
    (hcnt : ∀ d, M.countP (isDefFor d) ≤ 1) :
    ∃ defsM, collectDefs M = some defsM := by
  induction M with
  | nil => exact ⟨[], rfl⟩
  | cons ax tail ih =>
    have hvalid' : ∀ d body, .datatypeDefinition d body ∈ tail →
        d ≠ literalDatatype ∧ supportedDatatype d = false :=
      fun d body hm => hvalid d body (List.mem_cons_of_mem _ hm)
    have hcnt' : ∀ d, tail.countP (isDefFor d) ≤ 1 := fun d => by
      have h := hcnt d
      simp only [List.countP_cons] at h
      omega
    obtain ⟨tailDefs, ht⟩ := ih hvalid' hcnt'
    cases ax with
    | datatypeDefinition d b =>
      have hv := hvalid d b (List.mem_cons_self ..)
      have hcond : (d == literalDatatype || supportedDatatype d) = false := by
        simp [hv.1, hv.2]
      have hzero : tail.countP (isDefFor d) = 0 := by
        have h := hcnt d
        simp only [List.countP_cons, isDefFor, beq_self_eq_true, ↓reduceIte] at h
        omega
      have hnone : tailDefs.lookup d = none := by
        cases hl : tailDefs.lookup d with
        | none => rfl
        | some body =>
          have hm := (collectDefs_facts ht).2.2.2 d body |>.mp hl
          have hne := List.countP_eq_zero.mp hzero _ hm
          simp [isDefFor] at hne
      refine ⟨(d, b) :: tailDefs, ?_⟩
      simp [collectDefs, hcond, ht, hnone]
    | _ => exact ⟨tailDefs, ht⟩

private theorem botModule_datatypeDef_mem_iff {o M : Ontology} {seed σ : Sig}
    (hv : ValidBotModule o seed M σ) (d : IRI) (body : DataRange) :
    .datatypeDefinition d body ∈ M ↔ .datatypeDefinition d body ∈ o := by
  constructor
  · exact hv.subset _
  · intro hm
    by_cases hin : .datatypeDefinition d body ∈ M
    · exact hin
    · have hloc := hv.localRest _ hm hin
      simp [isBotLocalAxiom] at hloc

/-- Every ⊥-locality module with bounded multiplicities retains all datatype definitions of `o`
    without duplication, so `collectDefs` succeeds with the same lookup table and length. -/
theorem collectDefs_of_botModule {o M : Ontology} {seed σ : Sig} {defs : DatatypeDefs}
    (hdefs : collectDefs o = some defs) (hv : ValidBotModule o seed M σ)
    (hcntM : ∀ P : Axiom → Bool, M.countP P ≤ o.countP P) :
    ∃ defsM, collectDefs M = some defsM ∧
      (∀ d, defsM.lookup d = defs.lookup d) ∧ defsM.length = defs.length := by
  obtain ⟨hvalid, hcnt, hnd, hmem⟩ := collectDefs_facts hdefs
  obtain ⟨defsM, hM⟩ := collectDefs_exists_of_bounds
    (fun d body hm => hvalid d body (hv.subset _ hm))
    (fun d => Nat.le_trans (hcntM (isDefFor d)) (hcnt d))
  obtain ⟨_, _, hndM, hmemM⟩ := collectDefs_facts hM
  have hlook : ∀ d, defsM.lookup d = defs.lookup d := by
    intro d
    cases h1 : defsM.lookup d with
    | some b =>
      exact ((hmem d b).mpr ((botModule_datatypeDef_mem_iff hv d b).mp
        ((hmemM d b).mp h1))).symm
    | none =>
      cases h2 : defs.lookup d with
      | none => rfl
      | some b =>
        have := (hmemM d b).mpr ((botModule_datatypeDef_mem_iff hv d b).mpr ((hmem d b).mp h2))
        rw [h1] at this
        cases this
  have hkeys : ∀ d, d ∈ defsM.map Prod.fst ↔ d ∈ defs.map Prod.fst := fun d => by
    rw [← lookup_isSome_iff_mem_keys, ← lookup_isSome_iff_mem_keys, hlook d]
  have hle1 := nodup_length_le_of_subset' hndM (fun d hd => (hkeys d).mp hd)
  have hle2 := nodup_length_le_of_subset' hnd (fun d hd => (hkeys d).mpr hd)
  simp only [List.length_map] at hle1 hle2
  exact ⟨defsM, hM, hlook, Nat.le_antisymm hle1 hle2⟩

private theorem expandOnce_congr {d₁ d₂ : DatatypeDefs} (h : ∀ x, d₁.lookup x = d₂.lookup x) :
    ∀ r, expandOnce d₁ r = expandOnce d₂ r
  | .datatype t => by simp [expandOnce, h t]
  | .complement r => by simp only [expandOnce, expandOnce_congr h r]
  | .intersection a b => by simp only [expandOnce, expandOnce_congr h a, expandOnce_congr h b]
  | .union a b => by simp only [expandOnce, expandOnce_congr h a, expandOnce_congr h b]
  | .oneOf _ => rfl
  | .restriction _ _ => rfl

private theorem expandRange_congr {d₁ d₂ : DatatypeDefs} (h : ∀ x, d₁.lookup x = d₂.lookup x) :
    ∀ n r, expandRange d₁ n r = expandRange d₂ n r
  | 0, _ => rfl
  | n + 1, r => by simp only [expandRange, expandOnce_congr h, expandRange_congr h n]

private theorem hasDefinedDatatype_congr {d₁ d₂ : DatatypeDefs}
    (h : ∀ x, d₁.lookup x = d₂.lookup x) :
    ∀ r, hasDefinedDatatype d₁ r = hasDefinedDatatype d₂ r
  | .datatype t => by simp [hasDefinedDatatype, h t]
  | .complement r => hasDefinedDatatype_congr h r
  | .intersection a b => by
    simp only [hasDefinedDatatype, hasDefinedDatatype_congr h a, hasDefinedDatatype_congr h b]
  | .union a b => by
    simp only [hasDefinedDatatype, hasDefinedDatatype_congr h a, hasDefinedDatatype_congr h b]
  | .oneOf _ => rfl
  | .restriction t _ => by simp [hasDefinedDatatype, h t]

private theorem unfoldDataRange_congr {d₁ d₂ : DatatypeDefs}
    (hl : ∀ x, d₁.lookup x = d₂.lookup x) (hlen : d₁.length = d₂.length) (r : DataRange) :
    unfoldDataRange d₁ r = unfoldDataRange d₂ r := by
  simp only [unfoldDataRange, hlen, expandRange_congr hl, hasDefinedDatatype_congr hl]

private theorem unfoldClassExpr_congr {d₁ d₂ : DatatypeDefs}
    (hl : ∀ x, d₁.lookup x = d₂.lookup x) (hlen : d₁.length = d₂.length) :
    ∀ c, unfoldClassExpr d₁ c = unfoldClassExpr d₂ c
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ | .dataValue _ _ => rfl
  | .complement c => by simp only [unfoldClassExpr, unfoldClassExpr_congr hl hlen c]
  | .intersection a b => by
    simp only [unfoldClassExpr, unfoldClassExpr_congr hl hlen a, unfoldClassExpr_congr hl hlen b]
  | .union a b => by
    simp only [unfoldClassExpr, unfoldClassExpr_congr hl hlen a, unfoldClassExpr_congr hl hlen b]
  | .objectSome _ c => by simp only [unfoldClassExpr, unfoldClassExpr_congr hl hlen c]
  | .objectAll _ c => by simp only [unfoldClassExpr, unfoldClassExpr_congr hl hlen c]
  | .objectMin _ _ c => by simp only [unfoldClassExpr, unfoldClassExpr_congr hl hlen c]
  | .objectMax _ _ c => by simp only [unfoldClassExpr, unfoldClassExpr_congr hl hlen c]
  | .objectExact _ _ c => by simp only [unfoldClassExpr, unfoldClassExpr_congr hl hlen c]
  | .dataSome _ d => by simp only [unfoldClassExpr, unfoldDataRange_congr hl hlen d]
  | .dataAll _ d => by simp only [unfoldClassExpr, unfoldDataRange_congr hl hlen d]
  | .dataMin _ _ d => by simp only [unfoldClassExpr, unfoldDataRange_congr hl hlen d]
  | .dataMax _ _ d => by simp only [unfoldClassExpr, unfoldDataRange_congr hl hlen d]
  | .dataExact _ _ d => by simp only [unfoldClassExpr, unfoldDataRange_congr hl hlen d]

private theorem mapM_congr {α β : Type} {f g : α → Option β} (h : ∀ x, f x = g x) :
    ∀ xs : List α, xs.mapM f = xs.mapM g
  | [] => rfl
  | x :: xs => by simp only [List.mapM_cons, h x, mapM_congr h xs]

private theorem unfoldAxiom_congr {d₁ d₂ : DatatypeDefs}
    (hl : ∀ x, d₁.lookup x = d₂.lookup x) (hlen : d₁.length = d₂.length) (ax : Axiom) :
    unfoldAxiom d₁ ax = unfoldAxiom d₂ ax := by
  cases ax <;> simp only [unfoldAxiom, unfoldClassExpr_congr hl hlen,
    unfoldDataRange_congr hl hlen, mapM_congr (unfoldClassExpr_congr hl hlen)]

private theorem mapM_subset {α β : Type} {f : α → Option β} {xs ys : List α} {zs : List β}
    (hsub : ∀ x ∈ xs, x ∈ ys) (hy : ys.mapM f = some zs) :
    ∃ ws, xs.mapM f = some ws ∧ ∀ w ∈ ws, w ∈ zs := by
  have hall : ∀ y ∈ ys, ∃ z ∈ zs, f y = some z := by
    clear hsub xs
    induction ys generalizing zs with
    | nil => intro y hy; cases hy
    | cons a rest ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hy
      obtain ⟨b, hb, bs, hbs, rfl⟩ := hy
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨b, List.mem_cons_self .., hb⟩
      · obtain ⟨z, hz, hfz⟩ := ih hbs y hy'
        exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
  induction xs with
  | nil => exact ⟨[], rfl, fun _ h => nomatch h⟩
  | cons a rest ih =>
    obtain ⟨b, hb, hfa⟩ := hall a (hsub a (List.mem_cons_self ..))
    obtain ⟨bs, hbs, hsubB⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    refine ⟨b :: bs, by simp [List.mapM_cons, hfa, hbs], fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hb
    · exact hsubB w hw'

private theorem lookup_of_mem_nodup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)}, (xs.map Prod.fst).Nodup → ∀ {k v}, (k, v) ∈ xs → xs.lookup k = some v
  | [], _, _, _, hm => nomatch hm
  | (a, b) :: tl, hnd, k, v, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq; simp [List.lookup]
    · have hne : k ≠ a := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨(k, v), htl, rfl⟩)
      simp [List.lookup, beq_false_of_ne hne, lookup_of_mem_nodup hnd.2 htl]

private theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {k v}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: tl, k, v, h => by
    simp only [List.lookup] at h
    by_cases he : k = a
    · subst he
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · simp only [beq_false_of_ne he] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem unfoldOntology_of_botModule {o M : Ontology} {seed σ : Sig}
    {defs : DatatypeDefs} {o' : Ontology}
    (hunf : unfoldOntology o = some (defs, o')) (hv : ValidBotModule o seed M σ)
    (hcntM : ∀ P : Axiom → Bool, M.countP P ≤ o.countP P) :
    ∃ defsM M', unfoldOntology M = some (defsM, M') ∧
      (∀ d, defsM.lookup d = defs.lookup d) ∧ defsM.length = defs.length ∧
      (∀ ax ∈ M', ax ∈ o') := by
  unfold unfoldOntology at hunf
  obtain ⟨defs0, hc0, hrest⟩ := Option.bind_eq_some_iff.mp hunf
  split at hrest; rotate_left; · cases hrest
  rename_i hacyc
  obtain ⟨axs, hmap, heq⟩ := Option.map_eq_some_iff.mp hrest
  injection heq with hdefsEq ho'Eq
  subst hdefsEq; subst ho'Eq
  obtain ⟨defsM, hcM, hlook, hlen⟩ := collectDefs_of_botModule hc0 hv hcntM
  have hacycM : defsAcyclic defsM = true := by
    unfold defsAcyclic at hacyc ⊢
    rw [List.all_eq_true] at hacyc ⊢
    intro kv hkv
    rcases kv with ⟨d, body⟩
    have hndM := (collectDefs_facts hcM).2.2.1
    have hlk : defs0.lookup d = some body := (hlook d).symm.trans (lookup_of_mem_nodup hndM hkv)
    have hk := hacyc (d, body) (mem_of_lookup hlk)
    simpa only [hlen, expandRange_congr hlook, hasDefinedDatatype_congr hlook] using hk
  obtain ⟨axsM, hmapM, hsubAxs⟩ := mapM_subset hv.subset hmap
  rw [← mapM_congr (unfoldAxiom_congr hlook hlen) M] at hmapM
  refine ⟨defsM, axsM.filterMap id, ?_, hlook, hlen, ?_⟩
  · simp [unfoldOntology, hcM, hacycM, hmapM]
  · intro ax hax
    obtain ⟨opt, hopt, hid⟩ := List.mem_filterMap.mp hax
    exact List.mem_filterMap.mpr ⟨opt, hsubAxs opt hopt, hid⟩

/-! ### 3. Additive characterization of `addAxiom` and `normalize` -/

private theorem addAxiom_empty_spec {p p' : Problem} {ax : Axiom}
    (h : addAxiom p ax = some p') :
    ∃ δ, addAxiom {} ax = some δ ∧
      p'.root = p.root ∧
      (∀ q, q ∈ p'.tbox ↔ q ∈ δ.tbox ∨ q ∈ p.tbox) ∧
      (∀ rs, rs ∈ p'.rules ↔ rs ∈ δ.rules ∨ rs ∈ p.rules) ∧
      (∀ c, c ∈ p'.chains ↔ c ∈ δ.chains ∨ c ∈ p.chains) ∧
      (∀ r, r ∈ p'.chars.irreflexive ↔ r ∈ δ.chars.irreflexive ∨ r ∈ p.chars.irreflexive) ∧
      (∀ r, r ∈ p'.chars.asymmetric ↔ r ∈ δ.chars.asymmetric ∨ r ∈ p.chars.asymmetric) ∧
      (∀ rs, rs ∈ p'.chars.disjoint ↔ rs ∈ δ.chars.disjoint ∨ rs ∈ p.chars.disjoint) ∧
      (∀ rd, rd ∈ p'.dataRanges ↔ rd ∈ δ.dataRanges ∨ rd ∈ p.dataRanges) ∧
      (∀ k, k ∈ p'.keys ↔ k ∈ δ.keys ∨ k ∈ p.keys) ∧
      (∀ ac, ac ∈ p'.classAssertions ↔ ac ∈ δ.classAssertions ∨ ac ∈ p.classAssertions) ∧
      (∀ dal, dal ∈ p'.dataAssertions ↔ dal ∈ δ.dataAssertions ∨ dal ∈ p.dataAssertions) ∧
      (∀ dal, dal ∈ p'.negDataAssertions ↔
        dal ∈ δ.negDataAssertions ∨ dal ∈ p.negDataAssertions) := by
  cases ax with
  | subObjectProperty r s =>
    by_cases hc :
        (objPropName s == topObjectProperty || objPropName r == bottomObjectProperty) = true
    · simp only [addAxiom, hc, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h; exact ⟨{}, rfl, by simp⟩
    · simp only [addAxiom, hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h; exact ⟨_, rfl, by simp⟩
  | subObjectPropertyChain rs s =>
    by_cases hc : rs.length < 2
    · simp [addAxiom, hc] at h
    · simp only [addAxiom, hc, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h; exact ⟨_, rfl, by simp⟩
  | subDataProperty r s =>
    by_cases hc : (s == topDataProperty || r == bottomDataProperty) = true
    · simp only [addAxiom, hc, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h; exact ⟨{}, rfl, by simp⟩
    · simp only [addAxiom, hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h; exact ⟨_, rfl, by simp⟩
  | datatypeDefinition _ _ => simp [addAxiom] at h
  | objectAssertion r a b =>
    cases r <;> (simp only [addAxiom, Option.some.injEq] at h; subst h; exact ⟨_, rfl, by simp⟩)
  | negativeObjectAssertion r a b =>
    cases r <;> (simp only [addAxiom, Option.some.injEq] at h; subst h; exact ⟨_, rfl, by simp⟩)
  | _ =>
    simp only [addAxiom, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, by simp [List.mem_append, List.mem_cons, or_assoc]⟩

private theorem addAxiom_some_of_empty {ax : Axiom} {δ : Problem}
    (h : addAxiom {} ax = some δ) (p : Problem) :
    ∃ p', addAxiom p ax = some p' := by
  cases ax with
  | subObjectProperty r s =>
    by_cases hc :
        (objPropName s == topObjectProperty || objPropName r == bottomObjectProperty) = true <;>
      simp [addAxiom, hc]
  | subObjectPropertyChain rs s =>
    by_cases hc : rs.length < 2
    · simp [addAxiom, hc] at h
    · simp [addAxiom, hc]
  | subDataProperty r s =>
    by_cases hc : (s == topDataProperty || r == bottomDataProperty) = true <;>
      simp [addAxiom, hc]
  | datatypeDefinition _ _ => simp [addAxiom] at h
  | objectAssertion r a b => cases r <;> exact ⟨_, rfl⟩
  | negativeObjectAssertion r a b => cases r <;> exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

private structure HasDeltaMem (o : Ontology) (init p : Problem) : Prop where
  allSome : ∀ ax ∈ o, (addAxiom {} ax).isSome = true
  root : p.root = init.root
  tbox : ∀ q, q ∈ p.tbox ↔
    q ∈ init.tbox ∨ ∃ ax ∈ o, ∃ δ, addAxiom {} ax = some δ ∧ q ∈ δ.tbox
  rules : ∀ rs, rs ∈ p.rules ↔
    rs ∈ init.rules ∨ ∃ ax ∈ o, ∃ δ, addAxiom {} ax = some δ ∧ rs ∈ δ.rules
  chains : ∀ c, c ∈ p.chains ↔
    c ∈ init.chains ∨ ∃ ax ∈ o, ∃ δ, addAxiom {} ax = some δ ∧ c ∈ δ.chains
  irreflexive : ∀ r, r ∈ p.chars.irreflexive ↔
    r ∈ init.chars.irreflexive ∨
      ∃ ax ∈ o, ∃ δ, addAxiom {} ax = some δ ∧ r ∈ δ.chars.irreflexive
  asymmetric : ∀ r, r ∈ p.chars.asymmetric ↔
    r ∈ init.chars.asymmetric ∨
      ∃ ax ∈ o, ∃ δ, addAxiom {} ax = some δ ∧ r ∈ δ.chars.asymmetric
  disjoint : ∀ rs, rs ∈ p.chars.disjoint ↔
    rs ∈ init.chars.disjoint ∨
      ∃ ax ∈ o, ∃ δ, addAxiom {} ax = some δ ∧ rs ∈ δ.chars.disjoint
  dataRanges : ∀ rd, rd ∈ p.dataRanges ↔
    rd ∈ init.dataRanges ∨ ∃ ax ∈ o, ∃ δ, addAxiom {} ax = some δ ∧ rd ∈ δ.dataRanges
  keys : ∀ k, k ∈ p.keys ↔
    k ∈ init.keys ∨ ∃ ax ∈ o, ∃ δ, addAxiom {} ax = some δ ∧ k ∈ δ.keys
  classAssertions : ∀ ac, ac ∈ p.classAssertions ↔
    ac ∈ init.classAssertions ∨
      ∃ ax ∈ o, ∃ δ, addAxiom {} ax = some δ ∧ ac ∈ δ.classAssertions
  dataAssertions : ∀ dal, dal ∈ p.dataAssertions ↔
    dal ∈ init.dataAssertions ∨
      ∃ ax ∈ o, ∃ δ, addAxiom {} ax = some δ ∧ dal ∈ δ.dataAssertions
  negDataAssertions : ∀ dal, dal ∈ p.negDataAssertions ↔
    dal ∈ init.negDataAssertions ∨
      ∃ ax ∈ o, ∃ δ, addAxiom {} ax = some δ ∧ dal ∈ δ.negDataAssertions

private theorem foldlM_addAxiom_delta : ∀ (o : Ontology) (init p : Problem),
    o.foldlM addAxiom init = some p → HasDeltaMem o init p
  | [], init, p, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨(fun _ hm => nomatch hm), rfl, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp⟩
  | ax :: rest, init, p, h => by
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨mid, hmid, hrest⟩ := h
    obtain ⟨δ, hδ, hroot, ht, hr, hc, hir, has, hdj, hdr, hk, hca, hda, hnda⟩ :=
      addAxiom_empty_spec hmid
    have ih := foldlM_addAxiom_delta rest mid p hrest
    have lift : ∀ {α : Type} (F : Problem → List α),
        (∀ x, x ∈ F mid ↔ x ∈ F δ ∨ x ∈ F init) →
        (∀ x, x ∈ F p ↔ x ∈ F mid ∨ ∃ a ∈ rest, ∃ d, addAxiom {} a = some d ∧ x ∈ F d) →
        (∀ x, x ∈ F p ↔ x ∈ F init ∨ ∃ a ∈ ax :: rest, ∃ d, addAxiom {} a = some d ∧ x ∈ F d) := by
      intro α F h1 h2 x
      rw [h2 x, h1 x]
      constructor
      · rintro ((hx | hx) | ⟨a, ha, d, hd, hxd⟩)
        · exact Or.inr ⟨ax, List.mem_cons_self .., δ, hδ, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, d, hd, hxd⟩
      · rintro (hx | ⟨a, ha, d, hd, hxd⟩)
        · exact Or.inl (Or.inr hx)
        · rcases List.mem_cons.mp ha with rfl | ha'
          · rw [hδ] at hd; injection hd with hd; subst hd
            exact Or.inl (Or.inl hxd)
          · exact Or.inr ⟨a, ha', d, hd, hxd⟩
    refine ⟨fun a ha => ?_, ih.root.trans hroot,
      lift (·.tbox) ht ih.tbox,
      lift (·.rules) hr ih.rules,
      lift (·.chains) hc ih.chains,
      lift (fun q => q.chars.irreflexive) hir ih.irreflexive,
      lift (fun q => q.chars.asymmetric) has ih.asymmetric,
      lift (fun q => q.chars.disjoint) hdj ih.disjoint,
      lift (·.dataRanges) hdr ih.dataRanges,
      lift (·.keys) hk ih.keys,
      lift (·.classAssertions) hca ih.classAssertions,
      lift (·.dataAssertions) hda ih.dataAssertions,
      lift (·.negDataAssertions) hnda ih.negDataAssertions⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp [hδ]
    · exact ih.allSome a ha'

private theorem foldlM_addAxiom_exists : ∀ (o : Ontology) (init : Problem),
    (∀ ax ∈ o, (addAxiom {} ax).isSome = true) →
    ∃ p, o.foldlM addAxiom init = some p
  | [], init, _ => ⟨init, rfl⟩
  | ax :: rest, init, hall => by
    obtain ⟨δ, hδ⟩ := Option.isSome_iff_exists.mp (hall ax (List.mem_cons_self ..))
    obtain ⟨mid, hmid⟩ := addAxiom_some_of_empty hδ init
    obtain ⟨p, hp⟩ := foldlM_addAxiom_exists rest mid
      (fun a ha => hall a (List.mem_cons_of_mem _ ha))
    exact ⟨p, by simp [List.foldlM_cons, hmid, hp]⟩

theorem normalize_of_subset {o₁ o₂ : Ontology} {p₂ : Problem}
    (hsub : ∀ ax ∈ o₁, ax ∈ o₂) (hn₂ : normalize o₂ = some p₂) :
    ∃ p₁, normalize o₁ = some p₁ ∧ ProblemFieldSubset p₁ p₂ := by
  have hd₂ := foldlM_addAxiom_delta o₂ {} p₂ hn₂
  obtain ⟨p₁, hn₁⟩ := foldlM_addAxiom_exists o₁ {} (fun ax hax => hd₂.allSome ax (hsub ax hax))
  have hd₁ := foldlM_addAxiom_delta o₁ {} p₁ hn₁
  have mono : ∀ {α : Type} (F : Problem → List α),
      (∀ x, x ∈ F p₁ ↔ x ∈ F {} ∨ ∃ a ∈ o₁, ∃ d, addAxiom {} a = some d ∧ x ∈ F d) →
      (∀ x, x ∈ F p₂ ↔ x ∈ F {} ∨ ∃ a ∈ o₂, ∃ d, addAxiom {} a = some d ∧ x ∈ F d) →
      ∀ x ∈ F p₁, x ∈ F p₂ := by
    intro α F h1 h2 x hx
    rw [h2 x]
    rcases (h1 x).mp hx with hx0 | ⟨a, ha, d, hd, hxd⟩
    · exact Or.inl hx0
    · exact Or.inr ⟨a, hsub a ha, d, hd, hxd⟩
  exact ⟨p₁, hn₁,
    ⟨hd₁.root.trans hd₂.root.symm,
     mono (·.tbox) hd₁.tbox hd₂.tbox,
     mono (·.rules) hd₁.rules hd₂.rules,
     mono (·.chains) hd₁.chains hd₂.chains,
     mono (fun q => q.chars.irreflexive) hd₁.irreflexive hd₂.irreflexive,
     mono (fun q => q.chars.asymmetric) hd₁.asymmetric hd₂.asymmetric,
     mono (fun q => q.chars.disjoint) hd₁.disjoint hd₂.disjoint,
     mono (·.dataRanges) hd₁.dataRanges hd₂.dataRanges,
     mono (·.keys) hd₁.keys hd₂.keys,
     mono (·.classAssertions) hd₁.classAssertions hd₂.classAssertions,
     mono (·.dataAssertions) hd₁.dataAssertions hd₂.dataAssertions,
     mono (·.negDataAssertions) hd₁.negDataAssertions hd₂.negDataAssertions⟩⟩

/-- `normalizeWithDefs` succeeds on any ⊥-locality module with bounded multiplicities,
    producing a problem whose root is `.top` and whose fields are contained in `p`. -/
theorem normalizeWithDefs_of_botModule {o M : Ontology} {seed σ : Sig}
    {defs : DatatypeDefs} {p : Problem}
    (hn : normalizeWithDefs o = some (defs, p)) (hv : ValidBotModule o seed M σ)
    (hcntM : ∀ P : Axiom → Bool, M.countP P ≤ o.countP P) :
    ∃ defsM pM, normalizeWithDefs M = some (defsM, pM) ∧
      pM.root = .top ∧ ProblemFieldSubset pM p := by
  unfold normalizeWithDefs at hn ⊢
  obtain ⟨⟨defs', o'⟩, hunf, hmap⟩ := Option.bind_eq_some_iff.mp hn
  obtain ⟨p', hnorm, heq⟩ := Option.map_eq_some_iff.mp hmap
  injection heq with hdefsEq hpEq
  subst hdefsEq; subst hpEq
  obtain ⟨defsM, M', hunfM, _, _, hsubM⟩ := unfoldOntology_of_botModule hunf hv hcntM
  obtain ⟨pM, hnormM, hsubP⟩ := normalize_of_subset hsubM hnorm
  have hroot : pM.root = .top := (foldlM_addAxiom_delta M' {} pM hnormM).root
  exact ⟨defsM, pM, by simp [hunfM, hnormM], hroot, hsubP⟩

/-! ### 4. Prepending `existsWitnessAxiom (a ⊓ ¬b)` -/

/-- The single `SROIQD.Inclusion` produced by normalizing
    `existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))`. -/
def namedWitnessInclusion (a b : IRI) : Inclusion :=
  ⟨.top, .some (topObjectProperty, false)
    (.conj (normClassExpr (.named a)) (normClassExpr (.named b)).dual)⟩

/-- Prepending `existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))`
    to any normalizable ontology succeeds in `normalizeWithDefs`, keeps `root = .top`,
    keeps every non-`tbox` field identical (up to membership), and adds only
    `namedWitnessInclusion a b` to `tbox`. -/
theorem normalizeWithDefs_cons_namedWitness {M : Ontology} {defsM : DatatypeDefs} {pM : Problem}
    (hn : normalizeWithDefs M = some (defsM, pM)) (a b : IRI) :
    ∃ pW,
      normalizeWithDefs
        (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) :: M) =
        some (defsM, pW) ∧
      pW.root = .top ∧
      (∀ q ∈ pW.tbox, q ∈ pM.tbox ∨ q = namedWitnessInclusion a b) ∧
      (∀ rs ∈ pW.rules, rs ∈ pM.rules) ∧
      (∀ c ∈ pW.chains, c ∈ pM.chains) ∧
      (∀ r ∈ pW.chars.irreflexive, r ∈ pM.chars.irreflexive) ∧
      (∀ r ∈ pW.chars.asymmetric, r ∈ pM.chars.asymmetric) ∧
      (∀ rs ∈ pW.chars.disjoint, rs ∈ pM.chars.disjoint) ∧
      (∀ rd ∈ pW.dataRanges, rd ∈ pM.dataRanges) ∧
      (∀ k ∈ pW.keys, k ∈ pM.keys) ∧
      (∀ ac ∈ pW.classAssertions, ac ∈ pM.classAssertions) ∧
      (∀ dal ∈ pW.dataAssertions, dal ∈ pM.dataAssertions) ∧
      (∀ dal ∈ pW.negDataAssertions, dal ∈ pM.negDataAssertions) := by
  let w := existsWitnessAxiom (.intersection (.named a) (.complement (.named b)))
  unfold normalizeWithDefs at hn ⊢
  obtain ⟨⟨defs', M'⟩, hunf, hmap⟩ := Option.bind_eq_some_iff.mp hn
  obtain ⟨p', hnorm, heq⟩ := Option.map_eq_some_iff.mp hmap
  injection heq with hdefsEq hpEq
  cases hdefsEq; cases hpEq
  unfold unfoldOntology at hunf
  obtain ⟨defs0, hc0, hrest⟩ := Option.bind_eq_some_iff.mp hunf
  split at hrest; rotate_left; · cases hrest
  rename_i hacyc
  obtain ⟨axs, hmapA, heq2⟩ := Option.map_eq_some_iff.mp hrest
  injection heq2 with hdefsEq2 hM'Eq
  cases hdefsEq2; cases hM'Eq
  have hcW : collectDefs (w :: M) = some defsM := hc0
  have hunfW_ax : unfoldAxiom defsM w = some (some w) := by
    simp [w, existsWitnessAxiom, unfoldAxiom, unfoldClassExpr]
  have hunfW : unfoldOntology (w :: M) = some (defsM, w :: axs.filterMap id) := by
    simp [unfoldOntology, hcW, hacyc, List.mapM_cons, hunfW_ax, hmapA]
  have haddW : addAxiom {} w = some { tbox := [namedWitnessInclusion a b] } := by
    simp [w, existsWitnessAxiom, addAxiom, normClassExpr, toOriented, namedWitnessInclusion]
  have hdM := foldlM_addAxiom_delta (axs.filterMap id) {} pM hnorm
  obtain ⟨pW, hnormW⟩ := foldlM_addAxiom_exists (w :: axs.filterMap id) {} (fun ax hax => by
    rcases List.mem_cons.mp hax with rfl | hax'
    · simp [haddW]
    · exact hdM.allSome ax hax')
  have hdW := foldlM_addAxiom_delta (w :: axs.filterMap id) {} pW hnormW
  have hnormW' : normalize (w :: axs.filterMap id) = some pW := hnormW
  have keepOther : ∀ {α : Type} (F : Problem → List α),
      F { tbox := [namedWitnessInclusion a b] } = [] →
      (∀ x, x ∈ F pW ↔ x ∈ F {} ∨ ∃ ax ∈ w :: axs.filterMap id, ∃ d,
        addAxiom {} ax = some d ∧ x ∈ F d) →
      (∀ x, x ∈ F pM ↔ x ∈ F {} ∨ ∃ ax ∈ axs.filterMap id, ∃ d,
        addAxiom {} ax = some d ∧ x ∈ F d) →
      ∀ x ∈ F pW, x ∈ F pM := by
    intro α F hnil hW hM x hx
    rw [hM x]
    rcases (hW x).mp hx with hx0 | ⟨ax, hax, d, hd, hxd⟩
    · exact Or.inl hx0
    · rcases List.mem_cons.mp hax with rfl | hax'
      · rw [haddW] at hd; injection hd with hd; subst hd
        rw [hnil] at hxd; cases hxd
      · exact Or.inr ⟨ax, hax', d, hd, hxd⟩
  have hnW : (unfoldOntology (w :: M)).bind
      (fun (defs, o') => (normalize o').map (defs, ·)) = some (defsM, pW) := by
    simp [hunfW, hnormW']
  refine ⟨pW, hnW, hdW.root, ?_,
    keepOther (·.rules) rfl hdW.rules hdM.rules,
    keepOther (·.chains) rfl hdW.chains hdM.chains,
    keepOther (fun q => q.chars.irreflexive) rfl hdW.irreflexive hdM.irreflexive,
    keepOther (fun q => q.chars.asymmetric) rfl hdW.asymmetric hdM.asymmetric,
    keepOther (fun q => q.chars.disjoint) rfl hdW.disjoint hdM.disjoint,
    keepOther (·.dataRanges) rfl hdW.dataRanges hdM.dataRanges,
    keepOther (·.keys) rfl hdW.keys hdM.keys,
    keepOther (·.classAssertions) rfl hdW.classAssertions hdM.classAssertions,
    keepOther (·.dataAssertions) rfl hdW.dataAssertions hdM.dataAssertions,
    keepOther (·.negDataAssertions) rfl hdW.negDataAssertions hdM.negDataAssertions⟩
  intro q hq
  rcases (hdW.tbox q).mp hq with hq0 | ⟨ax, hax, d, hd, hqd⟩
  · exact Or.inl ((hdM.tbox q).mpr (Or.inl hq0))
  · rcases List.mem_cons.mp hax with rfl | hax'
    · rw [haddW] at hd; injection hd with hd; subst hd
      exact Or.inr (List.mem_singleton.mp hqd)
    · exact Or.inl ((hdM.tbox q).mpr (Or.inr ⟨ax, hax', d, hd, hqd⟩))

end Sabrina.OWL2.Normalize
