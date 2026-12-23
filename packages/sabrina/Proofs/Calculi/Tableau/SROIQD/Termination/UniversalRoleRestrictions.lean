import Sabrina.Calculi.Tableau.SROIQD.Termination.UniversalRoleRestrictions
import Proofs.Calculi.Tableau.SROIQD.Termination.ChainAliases
import Proofs.Calculi.Tableau.SROIQD.Termination.TopChainNormalization

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.UniversalRoleRestrictions`. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank checkRegular findRank)

/-! ### 1. Universal-role semantics and innermost-first concept replacement -/

private theorem topRole_holds (i : Interpretation datatypeMap)
    (r : OrientedRole) (hr : r.1 = topObjectProperty) (x y : i.Object) :
    holdsOriented i r x y := by
  rcases r with ⟨name, _ | _⟩
  · change i.objectProperties name x y
    rw [show name = topObjectProperty from hr]
    exact i.topObjectExt x y
  · change i.objectProperties name y x
    rw [show name = topObjectProperty from hr]
    exact i.topObjectExt y x

private theorem holds_boolConcept (i : Interpretation datatypeMap) (x : i.Object) (b : Bool) :
    holds i x (boolConcept b) ↔ b = true := by
  cases b <;> simp [boolConcept, holds]

private theorem atLeast_congr {α : Type} {p q : α → Prop} (h : ∀ x, p x ↔ q x) (n : Nat) :
    AtLeast n p ↔ AtLeast n q := by
  simp only [AtLeast, h]

theorem holds_replaceTop_iff (i : Interpretation datatypeMap)
    {isSome : Bool} {target : Concept} {val : Bool}
    (htruth : topRestrictHolds i isSome target ↔ val = true)
    (x : i.Object) (c : Concept) :
    holds i x (c.replaceTop isSome target val) ↔ holds i x c := by
  induction c generalizing x with
  | top | bottom | lit | nom | self
  | dataSome | dataAll | dataValue | dataMin | dataMax => rfl
  | conj a b iha ihb => exact and_congr (iha x) (ihb x)
  | disj a b iha ihb => exact or_congr (iha x) (ihb x)
  | some r c ih =>
    unfold Concept.replaceTop
    split
    · rename_i hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨hr, his⟩, hc⟩ := hm
      subst his; subst hc
      rw [holds_boolConcept, ← htruth]
      simp only [topRestrictHolds, ↓reduceIte, holds]
      exact ⟨fun ⟨y, hy⟩ => ⟨y, topRole_holds i r hr x y, hy⟩,
             fun ⟨y, _, hy⟩ => ⟨y, hy⟩⟩
    · simp only [holds]
      exact exists_congr fun y => and_congr Iff.rfl (ih y)
  | all r c ih =>
    unfold Concept.replaceTop
    split
    · rename_i hm
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
      obtain ⟨⟨hr, his⟩, hc⟩ := hm
      subst his; subst hc
      rw [holds_boolConcept, ← htruth]
      simp only [topRestrictHolds, Bool.false_eq_true, ↓reduceIte, holds]
      exact ⟨fun hall y _ => hall y, fun hall y => hall y (topRole_holds i r hr x y)⟩
    · simp only [holds]
      exact forall_congr' fun y => imp_congr Iff.rfl (ih y)
  | min n r c ih =>
    simpa only [Concept.replaceTop, holds] using
      atLeast_congr (fun y => and_congr Iff.rfl (ih y)) n
  | max n r c ih =>
    simpa only [Concept.replaceTop, holds] using
      not_congr (atLeast_congr (fun y => and_congr Iff.rfl (ih y)) (n + 1))

theorem Concept.objProps_dual (c : Concept) : c.dual.objProps = c.objProps := by
  induction c with
  | min n _ _ => cases n <;> simp [Concept.dual, Concept.objProps]
  | dataMin n _ _ => cases n <;> simp [Concept.dual, Concept.objProps]
  | _ => simp_all [Concept.dual, Concept.objProps]

theorem Concept.objProps_replaceTop_subset (isSome : Bool) (target : Concept)
    (val : Bool) (c : Concept) :
    ∀ r ∈ (c.replaceTop isSome target val).objProps, r ∈ c.objProps := by
  induction c with
  | top | bottom | lit | nom | self
  | dataSome | dataAll | dataValue | dataMin | dataMax =>
    intro r hr; exact hr
  | conj a b iha ihb | disj a b iha ihb =>
    intro r hr
    simp only [Concept.replaceTop, Concept.objProps, List.mem_append] at hr ⊢
    exact hr.elim (Or.inl ∘ iha r) (Or.inr ∘ ihb r)
  | some r c ih | all r c ih =>
    intro s hs
    unfold Concept.replaceTop at hs
    split at hs
    · cases val <;> simp [boolConcept, Concept.objProps] at hs
    · simp only [Concept.objProps, List.mem_cons] at hs ⊢
      exact hs.elim Or.inl (Or.inr ∘ ih s)
  | min n r c ih | max n r c ih =>
    intro s hs
    simp only [Concept.replaceTop, Concept.objProps, List.mem_cons] at hs ⊢
    exact hs.elim Or.inl (Or.inr ∘ ih s)

theorem Concept.findInnermostTop_objProps_subset {c : Concept}
    {isSome : Bool} {target : Concept}
    (h : c.findInnermostTop = Option.some (isSome, target)) :
    ∀ r ∈ target.objProps, r ∈ c.objProps := by
  induction c with
  | top | bottom | lit | nom | self
  | dataSome | dataAll | dataValue | dataMin | dataMax =>
    simp [Concept.findInnermostTop] at h
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [Concept.findInnermostTop, orOpt_eq_some] at h
    intro r hr
    simp only [Concept.objProps, List.mem_append]
    rcases h with ha | ⟨_, hb⟩
    · exact Or.inl (iha ha r hr)
    · exact Or.inr (ihb hb r hr)
  | some r c ih | all r c ih =>
    simp only [Concept.findInnermostTop, orOpt_eq_some] at h
    intro s hs
    simp only [Concept.objProps, List.mem_cons]
    rcases h with hc | ⟨_, hself⟩
    · exact Or.inr (ih hc s hs)
    · by_cases hr : r.1 == topObjectProperty
      · simp only [hr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hself
        exact Or.inr (hself.2 ▸ hs)
      · simp [hr] at hself
  | min n r c ih | max n r c ih =>
    intro s hs
    simp only [Concept.objProps, List.mem_cons]
    exact Or.inr (ih h s hs)

theorem freshObjProp_not_mem (p : Problem) : freshObjProp p ∉ p.objProps := by
  intro h
  exact freshObjProp_not_mem_forbidden p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

private theorem dataHolds_withUniversalRole_iff (i : Interpretation datatypeMap)
    {w : IRI} (hnt : w ≠ topObjectProperty) (hnb : w ≠ bottomObjectProperty)
    (y : i.Data) (d : DataRange) :
    dataHolds (withUniversalRole i w hnt hnb) y d ↔ dataHolds i y d := by
  induction d with
  | datatype _ => rfl
  | complement _ ih => exact not_congr ih
  | intersection _ _ iha ihb => exact and_congr iha ihb
  | union _ _ iha ihb => exact or_congr iha ihb
  | oneOf _ => rfl
  | restriction _ _ => rfl

private theorem holdsOriented_withUniversalRole_ne (i : Interpretation datatypeMap)
    {w : IRI} (hnt : w ≠ topObjectProperty) (hnb : w ≠ bottomObjectProperty)
    {r : OrientedRole} (hne : r.1 ≠ w) (x y : i.Object) :
    holdsOriented (withUniversalRole i w hnt hnb) r x y ↔ holdsOriented i r x y := by
  rcases r with ⟨name, _ | _⟩ <;> simp [holdsOriented, withUniversalRole, hne]

private theorem holdsOriented_withUniversalRole_eq (i : Interpretation datatypeMap)
    {w : IRI} (hnt : w ≠ topObjectProperty) (hnb : w ≠ bottomObjectProperty)
    (x y : i.Object) :
    holdsOriented (withUniversalRole i w hnt hnb) (w, false) x y := by
  simp [holdsOriented, withUniversalRole]

private theorem objPath_withUniversalRole_iff (i : Interpretation datatypeMap)
    {w : IRI} (hnt : w ≠ topObjectProperty) (hnb : w ≠ bottomObjectProperty)
    {rs : List OrientedRole} (hfresh : ∀ r ∈ rs, r.1 ≠ w) (x y : i.Object) :
    objPath (withUniversalRole i w hnt hnb) rs x y ↔ objPath i rs x y := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    have hr : r.1 ≠ w := hfresh r (List.mem_cons_self ..)
    have hrs : ∀ s ∈ rs, s.1 ≠ w := fun s hs => hfresh s (List.mem_cons_of_mem _ hs)
    change (∃ z : i.Object, holdsOriented (withUniversalRole i w hnt hnb) r x z ∧
        objPath (withUniversalRole i w hnt hnb) rs z y) ↔
      ∃ z : i.Object, holdsOriented i r x z ∧ objPath i rs z y
    exact exists_congr fun z =>
      and_congr (holdsOriented_withUniversalRole_ne i hnt hnb hr x z) (ih hrs z)

theorem holds_withUniversalRole_iff (i : Interpretation datatypeMap)
    {w : IRI} (hnt : w ≠ topObjectProperty) (hnb : w ≠ bottomObjectProperty)
    {c : Concept} (hfresh : w ∉ c.objProps) (x : i.Object) :
    holds (withUniversalRole i w hnt hnb) x c ↔ holds i x c := by
  induction c generalizing x with
  | top | bottom => rfl
  | lit _ b => cases b <;> rfl
  | nom _ b => cases b <;> rfl
  | dataValue _ _ b => cases b <;> rfl
  | dataSome r d =>
    change (∃ y : i.Data, i.dataProperties r x y ∧ dataHolds (withUniversalRole i w hnt hnb) y d) ↔
      ∃ y : i.Data, i.dataProperties r x y ∧ dataHolds i y d
    exact exists_congr fun y => and_congr Iff.rfl (dataHolds_withUniversalRole_iff i hnt hnb y d)
  | dataAll r d =>
    change (∀ y : i.Data, i.dataProperties r x y → dataHolds (withUniversalRole i w hnt hnb) y d) ↔
      ∀ y : i.Data, i.dataProperties r x y → dataHolds i y d
    exact forall_congr' fun y => imp_congr Iff.rfl (dataHolds_withUniversalRole_iff i hnt hnb y d)
  | dataMin n r d =>
    change AtLeast n (fun y : i.Data => i.dataProperties r x y ∧ dataHolds (withUniversalRole i w hnt hnb) y d) ↔
      AtLeast n (fun y : i.Data => i.dataProperties r x y ∧ dataHolds i y d)
    exact atLeast_congr (fun y => and_congr Iff.rfl (dataHolds_withUniversalRole_iff i hnt hnb y d)) n
  | dataMax n r d =>
    change (¬ AtLeast (n + 1) (fun y : i.Data => i.dataProperties r x y ∧ dataHolds (withUniversalRole i w hnt hnb) y d)) ↔
      ¬ AtLeast (n + 1) (fun y : i.Data => i.dataProperties r x y ∧ dataHolds i y d)
    exact not_congr (atLeast_congr
      (fun y => and_congr Iff.rfl (dataHolds_withUniversalRole_iff i hnt hnb y d)) (n + 1))
  | self r b =>
    have hne : r.1 ≠ w := fun he => hfresh (by simp [Concept.objProps, he])
    cases b <;> simp [holds, holdsOriented_withUniversalRole_ne i hnt hnb hne]
  | conj a b iha ihb =>
    simp only [Concept.objProps, List.mem_append, not_or] at hfresh
    exact and_congr (iha hfresh.1 x) (ihb hfresh.2 x)
  | disj a b iha ihb =>
    simp only [Concept.objProps, List.mem_append, not_or] at hfresh
    exact or_congr (iha hfresh.1 x) (ihb hfresh.2 x)
  | some r c ih =>
    simp only [Concept.objProps, List.mem_cons, not_or] at hfresh
    have hne : r.1 ≠ w := Ne.symm hfresh.1
    change (∃ y : i.Object, holdsOriented (withUniversalRole i w hnt hnb) r x y ∧
        holds (withUniversalRole i w hnt hnb) y c) ↔
      ∃ y : i.Object, holdsOriented i r x y ∧ holds i y c
    exact exists_congr fun y =>
      and_congr (holdsOriented_withUniversalRole_ne i hnt hnb hne x y) (ih hfresh.2 y)
  | all r c ih =>
    simp only [Concept.objProps, List.mem_cons, not_or] at hfresh
    have hne : r.1 ≠ w := Ne.symm hfresh.1
    change (∀ y : i.Object, holdsOriented (withUniversalRole i w hnt hnb) r x y →
        holds (withUniversalRole i w hnt hnb) y c) ↔
      ∀ y : i.Object, holdsOriented i r x y → holds i y c
    exact forall_congr' fun y =>
      imp_congr (holdsOriented_withUniversalRole_ne i hnt hnb hne x y) (ih hfresh.2 y)
  | min n r c ih =>
    simp only [Concept.objProps, List.mem_cons, not_or] at hfresh
    have hne : r.1 ≠ w := Ne.symm hfresh.1
    change AtLeast n (fun y : i.Object => holdsOriented (withUniversalRole i w hnt hnb) r x y ∧
        holds (withUniversalRole i w hnt hnb) y c) ↔
      AtLeast n (fun y : i.Object => holdsOriented i r x y ∧ holds i y c)
    exact atLeast_congr
      (fun y => and_congr (holdsOriented_withUniversalRole_ne i hnt hnb hne x y) (ih hfresh.2 y)) n
  | max n r c ih =>
    simp only [Concept.objProps, List.mem_cons, not_or] at hfresh
    have hne : r.1 ≠ w := Ne.symm hfresh.1
    change (¬ AtLeast (n + 1) (fun y : i.Object => holdsOriented (withUniversalRole i w hnt hnb) r x y ∧
        holds (withUniversalRole i w hnt hnb) y c)) ↔
      ¬ AtLeast (n + 1) (fun y : i.Object => holdsOriented i r x y ∧ holds i y c)
    exact not_congr (atLeast_congr
      (fun y => and_congr (holdsOriented_withUniversalRole_ne i hnt hnb hne x y) (ih hfresh.2 y)) (n + 1))

private theorem problem_objProps_parts {p : Problem} {w : IRI} (h : w ∉ p.objProps) :
    (w ∉ p.root.objProps) ∧
    (∀ q ∈ p.tbox, w ∉ q.sub.objProps ∧ w ∉ q.sup.objProps) ∧
    (∀ rs ∈ p.rules, rs.1.1 ≠ w ∧ rs.2.1 ≠ w) ∧
    (∀ c ∈ p.chains, c.head ≠ w ∧ ∀ r ∈ c.body, r.1 ≠ w) ∧
    (∀ r ∈ p.chars.reflexive, r ≠ w) ∧
    (∀ r ∈ p.chars.irreflexive, r ≠ w) ∧
    (∀ r ∈ p.chars.asymmetric, r ≠ w) ∧
    (∀ rs ∈ p.chars.disjoint, rs.1.1 ≠ w ∧ rs.2.1 ≠ w) ∧
    (∀ k ∈ p.keys, w ∉ k.cls.objProps ∧ ∀ r ∈ k.objProps, r.1 ≠ w) ∧
    (∀ ac ∈ p.classAssertions, w ∉ ac.2.objProps) ∧
    (∀ rab ∈ p.objAssertions, rab.1 ≠ w) ∧
    (∀ rab ∈ p.negObjAssertions, rab.1 ≠ w) := by
  simp only [Problem.objProps, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false, not_or, not_exists, not_and] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.1.1.1.1.1.1.1.1.1.1.1
  · intro q hq
    exact h.1.1.1.1.1.1.1.1.1.1.2 q hq
  · intro rs hrs
    have h1 := h.1.1.1.1.1.1.1.1.1.2 rs hrs
    exact ⟨Ne.symm h1.1, Ne.symm h1.2⟩
  · intro c hc
    have h1 := h.1.1.1.1.1.1.1.1.2 c hc
    exact ⟨Ne.symm h1.1, fun r hr => h1.2 r hr⟩
  · intro r hr he; exact h.1.1.1.1.1.1.1.2 (he ▸ hr)
  · intro r hr he; exact h.1.1.1.1.1.1.2 (he ▸ hr)
  · intro r hr he; exact h.1.1.1.1.1.2 (he ▸ hr)
  · intro rs hrs
    have h1 := h.1.1.1.1.2 rs hrs
    exact ⟨Ne.symm h1.1, Ne.symm h1.2⟩
  · intro k hk
    exact h.1.1.1.2 k hk
  · intro ac hac; exact h.1.1.2 ac hac
  · intro rab hrab; exact h.1.2 rab hrab
  · intro rab hrab; exact h.2 rab hrab

theorem models_withUniversalRole_iff (p : Problem) (i : Interpretation datatypeMap)
    {w : IRI} (hnt : w ≠ topObjectProperty) (hnb : w ≠ bottomObjectProperty)
    (hfresh : w ∉ p.objProps) :
    p.Models (withUniversalRole i w hnt hnb) ↔ p.Models i := by
  obtain ⟨_, htbox, hrules, hchains, hrefl, hirrefl, hasym, hdisj, hkeys, hca, hoa, hnoa⟩ :=
    problem_objProps_parts hfresh
  let j := withUniversalRole i w hnt hnb
  have hobj (r : IRI) (hne : r ≠ w) (x y : i.Object) :
      j.objectProperties r x y ↔ i.objectProperties r x y := by
    simp [j, withUniversalRole, hne]
  constructor
  · intro hm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hm.subData, hm.disjointData, hm.funcData,
      ?_, ?_, ?_, ?_, ?_, hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩
    · intro q hq x hx
      have ⟨hs1, hs2⟩ := htbox q hq
      exact (holds_withUniversalRole_iff i hnt hnb hs2 x).mp
        (hm.tbox q hq x ((holds_withUniversalRole_iff i hnt hnb hs1 x).mpr hx))
    · intro rs hrs x y hxy
      have ⟨h1, h2⟩ := hrules rs hrs
      exact (holdsOriented_withUniversalRole_ne i hnt hnb h2 x y).mp
        (hm.rules rs hrs x y ((holdsOriented_withUniversalRole_ne i hnt hnb h1 x y).mpr hxy))
    · intro c hc x y hp
      have ⟨hh, hb⟩ := hchains c hc
      exact (hobj c.head hh x y).mp
        (hm.chains c hc x y ((objPath_withUniversalRole_iff i hnt hnb hb x y).mpr hp))
    · intro r hr x; exact (hobj r (hrefl r hr) x x).mp (hm.reflexive r hr x)
    · intro r hr x h; exact hm.irreflexive r hr x ((hobj r (hirrefl r hr) x x).mpr h)
    · intro r hr x y h1 h2
      exact hm.asymmetric r hr x y ((hobj r (hasym r hr) x y).mpr h1)
        ((hobj r (hasym r hr) y x).mpr h2)
    · intro rs hrs x y ⟨h1, h2⟩
      have ⟨hn1, hn2⟩ := hdisj rs hrs
      exact hm.disjoint rs hrs x y
        ⟨(holdsOriented_withUniversalRole_ne i hnt hnb hn1 x y).mpr h1,
         (holdsOriented_withUniversalRole_ne i hnt hnb hn2 x y).mpr h2⟩
    · intro rd hrd x y hxy
      exact (dataHolds_withUniversalRole_iff i hnt hnb y rd.2).mp (hm.dataRanges rd hrd x y hxy)
    · intro k hk x y hx hy hnx hny ho hd
      have ⟨hcls, hkop⟩ := hkeys k hk
      refine hm.keys k hk x y
        ((holds_withUniversalRole_iff i hnt hnb hcls x).mpr hx)
        ((holds_withUniversalRole_iff i hnt hnb hcls y).mpr hy)
        hnx hny ?_ hd
      intro r hr
      obtain ⟨z, hnz, hxz, hyz⟩ := ho r hr
      exact ⟨z, hnz,
        (holdsOriented_withUniversalRole_ne i hnt hnb (hkop r hr) x z).mpr hxz,
        (holdsOriented_withUniversalRole_ne i hnt hnb (hkop r hr) y z).mpr hyz⟩
    · intro ac hac
      exact (holds_withUniversalRole_iff i hnt hnb (hca ac hac) _).mp (hm.classAssertions ac hac)
    · intro rab hrab
      exact (hobj rab.1 (hoa rab hrab) _ _).mp (hm.objAssertions rab hrab)
    · intro rab hrab h
      exact hm.negObjAssertions rab hrab ((hobj rab.1 (hnoa rab hrab) _ _).mpr h)
  · intro hm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hm.subData, hm.disjointData, hm.funcData,
      ?_, ?_, ?_, ?_, ?_, hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩
    · intro q hq x hx
      have ⟨hs1, hs2⟩ := htbox q hq
      exact (holds_withUniversalRole_iff i hnt hnb hs2 x).mpr
        (hm.tbox q hq x ((holds_withUniversalRole_iff i hnt hnb hs1 x).mp hx))
    · intro rs hrs x y hxy
      have ⟨h1, h2⟩ := hrules rs hrs
      exact (holdsOriented_withUniversalRole_ne i hnt hnb h2 x y).mpr
        (hm.rules rs hrs x y ((holdsOriented_withUniversalRole_ne i hnt hnb h1 x y).mp hxy))
    · intro c hc x y hp
      have ⟨hh, hb⟩ := hchains c hc
      exact (hobj c.head hh x y).mpr
        (hm.chains c hc x y ((objPath_withUniversalRole_iff i hnt hnb hb x y).mp hp))
    · intro r hr x; exact (hobj r (hrefl r hr) x x).mpr (hm.reflexive r hr x)
    · intro r hr x h; exact hm.irreflexive r hr x ((hobj r (hirrefl r hr) x x).mp h)
    · intro r hr x y h1 h2
      exact hm.asymmetric r hr x y ((hobj r (hasym r hr) x y).mp h1)
        ((hobj r (hasym r hr) y x).mp h2)
    · intro rs hrs x y ⟨h1, h2⟩
      have ⟨hn1, hn2⟩ := hdisj rs hrs
      exact hm.disjoint rs hrs x y
        ⟨(holdsOriented_withUniversalRole_ne i hnt hnb hn1 x y).mp h1,
         (holdsOriented_withUniversalRole_ne i hnt hnb hn2 x y).mp h2⟩
    · intro rd hrd x y hxy
      exact (dataHolds_withUniversalRole_iff i hnt hnb y rd.2).mpr (hm.dataRanges rd hrd x y hxy)
    · intro k hk x y hx hy hnx hny ho hd
      have ⟨hcls, hkop⟩ := hkeys k hk
      refine hm.keys k hk x y
        ((holds_withUniversalRole_iff i hnt hnb hcls x).mp hx)
        ((holds_withUniversalRole_iff i hnt hnb hcls y).mp hy)
        hnx hny ?_ hd
      intro r hr
      obtain ⟨z, hnz, hxz, hyz⟩ := ho r hr
      exact ⟨z, hnz,
        (holdsOriented_withUniversalRole_ne i hnt hnb (hkop r hr) x z).mp hxz,
        (holdsOriented_withUniversalRole_ne i hnt hnb (hkop r hr) y z).mp hyz⟩
    · intro ac hac
      exact (holds_withUniversalRole_iff i hnt hnb (hca ac hac) _).mpr (hm.classAssertions ac hac)
    · intro rab hrab
      exact (hobj rab.1 (hoa rab hrab) _ _).mpr (hm.objAssertions rab hrab)
    · intro rab hrab h
      exact hm.negObjAssertions rab hrab ((hobj rab.1 (hnoa rab hrab) _ _).mp h)

theorem Problem.findInnermostTop_objProps_subset {p : Problem}
    {isSome : Bool} {target : Concept}
    (h : p.findInnermostTop = Option.some (isSome, target)) :
    ∀ r ∈ target.objProps, r ∈ p.objProps := by
  intro r hr
  simp only [Problem.findInnermostTop, orOpt_eq_some] at h
  simp only [Problem.objProps, List.mem_append, List.mem_flatMap]
  rcases h with hroot | ⟨_, ht | ⟨_, hk | ⟨_, hca⟩⟩⟩
  · have hm := Concept.findInnermostTop_objProps_subset hroot r hr
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm))))))))))
  · obtain ⟨q, hq, hqf⟩ := findFirst_some_mem ht
    have hqm : r ∈ q.sub.objProps ∨ r ∈ q.sup.objProps := by
      rcases orOpt_eq_some.mp hqf with hs | ⟨_, hsp⟩
      · exact Or.inl (Concept.findInnermostTop_objProps_subset hs r hr)
      · exact Or.inr (Concept.findInnermostTop_objProps_subset hsp r hr)
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨q, hq, hqm⟩))))))))))
  · obtain ⟨k, hk', hkf⟩ := findFirst_some_mem hk
    have hkm : r ∈ k.cls.objProps ∨ r ∈ k.objProps.map Prod.fst :=
      Or.inl (Concept.findInnermostTop_objProps_subset hkf r hr)
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hk', hkm⟩)))
  · obtain ⟨ac, hac, hacf⟩ := findFirst_some_mem hca
    have hm := Concept.findInnermostTop_objProps_subset hacf r hr
    exact Or.inl (Or.inl (Or.inr ⟨ac, hac, hm⟩))

theorem Problem.replaceTop_models_iff (p : Problem) (i : Interpretation datatypeMap)
    {isSome : Bool} {target : Concept} {val : Bool}
    (htruth : topRestrictHolds i isSome target ↔ val = true) :
    (p.replaceTop isSome target val).Models i ↔ p.Models i := by
  have htbox :
      (∀ q ∈ (p.replaceTop isSome target val).tbox, ∀ x, holds i x q.sub → holds i x q.sup) ↔
      (∀ q ∈ p.tbox, ∀ x, holds i x q.sub → holds i x q.sup) := by
    simp only [Problem.replaceTop, List.forall_mem_map, holds_replaceTop_iff i htruth]
  have hkeys :
      (∀ k ∈ (p.replaceTop isSome target val).keys, ∀ x y,
        holds i x k.cls → holds i y k.cls → i.named x → i.named y →
        (∀ r ∈ k.objProps, ∃ z, i.named z ∧ holdsOriented i r x z ∧ holdsOriented i r y z) →
        (∀ dp ∈ k.dataProps, ∃ z, i.dataProperties dp x z ∧ i.dataProperties dp y z) → x = y) ↔
      (∀ k ∈ p.keys, ∀ x y,
        holds i x k.cls → holds i y k.cls → i.named x → i.named y →
        (∀ r ∈ k.objProps, ∃ z, i.named z ∧ holdsOriented i r x z ∧ holdsOriented i r y z) →
        (∀ dp ∈ k.dataProps, ∃ z, i.dataProperties dp x z ∧ i.dataProperties dp y z) → x = y) := by
    simp only [Problem.replaceTop, List.forall_mem_map, holds_replaceTop_iff i htruth]
  have hca :
      (∀ ac ∈ (p.replaceTop isSome target val).classAssertions, holds i (i.individuals ac.1) ac.2) ↔
      (∀ ac ∈ p.classAssertions, holds i (i.individuals ac.1) ac.2) := by
    simp only [Problem.replaceTop, List.forall_mem_map, holds_replaceTop_iff i htruth]
  constructor
  · intro hm
    exact ⟨htbox.mp hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric,
      hm.disjoint, hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hkeys.mp hm.keys,
      hca.mp hm.classAssertions, hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds,
      hm.dataAssertions, hm.negDataAssertions⟩
  · intro hm
    exact ⟨htbox.mpr hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric,
      hm.disjoint, hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hkeys.mpr hm.keys,
      hca.mpr hm.classAssertions, hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds,
      hm.dataAssertions, hm.negDataAssertions⟩

private theorem branchTop_models_iff (p : Problem) (isSome : Bool) (target : Concept) (val : Bool)
    (i : Interpretation datatypeMap) :
    (p.branchTop isSome target val).Models i ↔
      (p.replaceTop isSome target val).Models i ∧
      (∀ x, holds i x (topConstraintGCI (freshObjProp p) isSome target val).sub →
            holds i x (topConstraintGCI (freshObjProp p) isSome target val).sup) := by
  constructor
  · intro hm
    have hg := hm.tbox _ (List.mem_cons_self ..)
    have ht : ∀ q ∈ (p.replaceTop isSome target val).tbox, ∀ x, holds i x q.sub → holds i x q.sup :=
      fun q hq => hm.tbox q (List.mem_cons_of_mem _ hq)
    exact ⟨⟨ht, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
      hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
      hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
      hm.negDataAssertions⟩, hg⟩
  · rintro ⟨hm, hg⟩
    refine ⟨?_, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
      hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
      hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
      hm.negDataAssertions⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact hg
    · exact hm.tbox q hmem

private theorem branchTop_sat_iff_aux {p : Problem} {isSome : Bool} {target : Concept}
    (w : IRI) (hw_eq : w = freshObjProp p)
    (hw_nt : w ≠ topObjectProperty) (hw_nb : w ≠ bottomObjectProperty)
    (hw_p : w ∉ p.objProps) (hw_t : w ∉ target.objProps) (hw_root : w ∉ p.root.objProps) :
    ((p.branchTop isSome target true).Sat ∨ (p.branchTop isSome target false).Sat) ↔ p.Sat := by
  constructor
  · intro hor
    rcases hor with ⟨i, hm, x₀, hroot⟩ | ⟨i, hm, x₀, hroot⟩
    · obtain ⟨hmr, hg⟩ := (branchTop_models_iff p isSome target true i).mp hm
      have htruth : topRestrictHolds i isSome target ↔ true = true := by
        cases isSome with
        | true =>
          simp only [topConstraintGCI, holds] at hg
          obtain ⟨y, _, hy⟩ := hg x₀ trivial
          exact ⟨fun _ => rfl, fun _ => ⟨y, hy⟩⟩
        | false =>
          simp only [topConstraintGCI, holds] at hg
          exact ⟨fun _ => rfl, fun _ y => hg y trivial⟩
      exact ⟨i, (p.replaceTop_models_iff i htruth).mp hmr, x₀,
        (holds_replaceTop_iff i htruth x₀ p.root).mp hroot⟩
    · obtain ⟨hmr, hg⟩ := (branchTop_models_iff p isSome target false i).mp hm
      have htruth : topRestrictHolds i isSome target ↔ false = true := by
        cases isSome with
        | true =>
          simp only [topConstraintGCI, holds] at hg
          exact ⟨fun ⟨y, hy⟩ => (hg y hy).elim, fun hf => Bool.noConfusion hf⟩
        | false =>
          simp only [topConstraintGCI, holds] at hg
          obtain ⟨y, _, hy⟩ := hg x₀ trivial
          have hny : ¬ holds i y target := (holds_dual i y target).mp hy
          exact ⟨fun hall => (hny (hall y)).elim, fun hf => Bool.noConfusion hf⟩
      exact ⟨i, (p.replaceTop_models_iff i htruth).mp hmr, x₀,
        (holds_replaceTop_iff i htruth x₀ p.root).mp hroot⟩
  · rintro ⟨i, hm, x₀, hroot⟩
    cases isSome with
    | true =>
      by_cases hex : ∃ y, holds i y target
      · left
        obtain ⟨y₀, hy₀⟩ := hex
        let j := withUniversalRole i w hw_nt hw_nb
        have hmj : p.Models j := (models_withUniversalRole_iff p i hw_nt hw_nb hw_p).mpr hm
        have hrootj : holds j x₀ p.root :=
          (holds_withUniversalRole_iff i hw_nt hw_nb hw_root x₀).mpr hroot
        have hy₀j : holds j y₀ target :=
          (holds_withUniversalRole_iff i hw_nt hw_nb hw_t y₀).mpr hy₀
        have htruth : topRestrictHolds j true target ↔ true = true :=
          ⟨fun _ => rfl, fun _ => ⟨y₀, hy₀j⟩⟩
        refine ⟨j, (branchTop_models_iff p true target true j).mpr ⟨?_, ?_⟩, x₀, ?_⟩
        · exact (p.replaceTop_models_iff j htruth).mpr hmj
        · intro x _
          rw [← hw_eq]
          exact ⟨y₀, holdsOriented_withUniversalRole_eq i hw_nt hw_nb x y₀, hy₀j⟩
        · exact (holds_replaceTop_iff j htruth x₀ p.root).mpr hrootj
      · right
        have htruth : topRestrictHolds i true target ↔ false = true :=
          ⟨fun h => (hex h).elim, fun hf => Bool.noConfusion hf⟩
        refine ⟨i, (branchTop_models_iff p true target false i).mpr ⟨?_, ?_⟩, x₀, ?_⟩
        · exact (p.replaceTop_models_iff i htruth).mpr hm
        · intro x hx
          exact hex ⟨x, hx⟩
        · exact (holds_replaceTop_iff i htruth x₀ p.root).mpr hroot
    | false =>
      by_cases hall : ∀ y, holds i y target
      · left
        have htruth : topRestrictHolds i false target ↔ true = true :=
          ⟨fun _ => rfl, fun _ => hall⟩
        refine ⟨i, (branchTop_models_iff p false target true i).mpr ⟨?_, ?_⟩, x₀, ?_⟩
        · exact (p.replaceTop_models_iff i htruth).mpr hm
        · intro x _; exact hall x
        · exact (holds_replaceTop_iff i htruth x₀ p.root).mpr hroot
      · right
        obtain ⟨y₀, hny₀⟩ := Classical.not_forall.mp hall
        let j := withUniversalRole i w hw_nt hw_nb
        have hmj : p.Models j := (models_withUniversalRole_iff p i hw_nt hw_nb hw_p).mpr hm
        have hrootj : holds j x₀ p.root :=
          (holds_withUniversalRole_iff i hw_nt hw_nb hw_root x₀).mpr hroot
        have hny₀j : ¬ holds j y₀ target := fun hy =>
          hny₀ ((holds_withUniversalRole_iff i hw_nt hw_nb hw_t y₀).mp hy)
        have htruth : topRestrictHolds j false target ↔ false = true :=
          ⟨fun hj => (hny₀j (hj y₀)).elim, fun hf => Bool.noConfusion hf⟩
        refine ⟨j, (branchTop_models_iff p false target false j).mpr ⟨?_, ?_⟩, x₀, ?_⟩
        · exact (p.replaceTop_models_iff j htruth).mpr hmj
        · intro x _
          rw [← hw_eq]
          exact ⟨y₀, holdsOriented_withUniversalRole_eq i hw_nt hw_nb x y₀,
            (holds_dual j y₀ target).mpr hny₀j⟩
        · exact (holds_replaceTop_iff j htruth x₀ p.root).mpr hrootj

theorem Problem.branchTop_sat_iff {p : Problem} {isSome : Bool} {target : Concept}
    (h : p.findInnermostTop = Option.some (isSome, target)) :
    ((p.branchTop isSome target true).Sat ∨ (p.branchTop isSome target false).Sat) ↔ p.Sat :=
  branchTop_sat_iff_aux (freshObjProp p) rfl
    (freshObjProp_ne_top p) (freshObjProp_ne_bottom p)
    (freshObjProp_not_mem p)
    (fun hm => freshObjProp_not_mem p (Problem.findInnermostTop_objProps_subset h _ hm))
    (problem_objProps_parts (freshObjProp_not_mem p)).1

theorem expandTopRestrictions_sat_iff (p : Problem) :
    (∃ q ∈ expandTopRestrictions p, q.Sat) ↔ p.Sat := by
  fun_induction expandTopRestrictions p with
  | case1 p hnone =>
    simp
  | case2 p isSome target hsome _ _ ihT ihF =>
    simp only [List.mem_append, or_and_right, exists_or, ihT, ihF]
    exact Problem.branchTop_sat_iff hsome

theorem expandTopRestrictions_eq_singleton_of_zero {p : Problem}
    (h : p.topRestrictCount = 0) :
    expandTopRestrictions p = [p] := by
  rw [expandTopRestrictions]
  split
  · rfl
  · rename_i isSome target hsome
    have hn : p.findInnermostTop = none := (Problem.findInnermostTop_none_iff p).mpr h
    rw [hn] at hsome
    cases hsome

theorem Concept.isSROIQD_implies_isSROIQDWithTop {c : Concept} (h : c.isSROIQD = true) :
    c.isSROIQDWithTop = true := by
  induction c with
  | top | bottom | lit | nom | self
  | dataSome | dataAll | dataValue | dataMin | dataMax => exact h
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [Concept.isSROIQD, Concept.isSROIQDWithTop, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | some r c ih | all r c ih =>
    simp only [Concept.isSROIQD, Concept.isSROIQDWithTop, isObjPropOrTop,
      Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨Or.inl h.1, ih h.2⟩
  | min n r c ih | max n r c ih =>
    simp only [Concept.isSROIQD, Concept.isSROIQDWithTop, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

theorem Problem.isSROIQD_implies_isSROIQDWithTop {p : Problem} {rank : Rank}
    (h : p.isSROIQD rank = true) :
    p.isSROIQDWithTop rank = true := by
  simp only [Problem.isSROIQD, Problem.isSROIQDWithTop, Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Concept.isSROIQD_implies_isSROIQDWithTop h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
    fun q hq => ⟨Concept.isSROIQD_implies_isSROIQDWithTop (h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 q hq).1,
                 Concept.isSROIQD_implies_isSROIQDWithTop (h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 q hq).2⟩⟩,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    fun ac hac => Concept.isSROIQD_implies_isSROIQDWithTop (h.1.1.1.1.1.1.1.1.1.1.1.2 ac hac)⟩,
    h.1.1.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.1.1.2⟩,
    fun k hk => ⟨⟨Concept.isSROIQD_implies_isSROIQDWithTop (h.1.1.1.1.1.1.1.1.2 k hk).1.1,
      (h.1.1.1.1.1.1.1.1.2 k hk).1.2⟩, (h.1.1.1.1.1.1.1.1.2 k hk).2⟩⟩,
    h.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.2⟩,
    h.1.1.1.1.2⟩,
    h.1.1.1.2⟩,
    h.1.1.2⟩,
    h.1.2⟩,
    h.2⟩

namespace Termination.BlockedForest

theorem decideSROIQDWithTopBool_iff {rank : Rank} {p : Problem}
    (h : p.isSROIQDWithTop rank = true) :
    decideSROIQDWithTopBool h = true ↔ p.Sat := by
  unfold decideSROIQDWithTopBool
  rw [List.any_eq_true, ← expandTopRestrictions_sat_iff p]
  constructor
  · rintro ⟨⟨q, hq⟩, _, hdec⟩
    exact ⟨q, hq, (decideSROIQDBool_iff (expandTopRestrictions_isSROIQD h q hq)).mp hdec⟩
  · rintro ⟨q, hq, hsat⟩
    exact ⟨⟨q, hq⟩, List.mem_attach _ _,
      (decideSROIQDBool_iff (expandTopRestrictions_isSROIQD h q hq)).mpr hsat⟩

theorem decideAfterExpandingUniversalRole_iff {o : Ontology} {b : Bool}
    (h : decideAfterExpandingUniversalRole? o = Option.some b) :
    b = true ↔ Satisfiable datatypeMap o := by
  simp only [decideAfterExpandingUniversalRole?, Option.bind_eq_some_iff] at h
  obtain ⟨⟨defs, p⟩, hnorm, rank, _, hb⟩ := h
  split at hb
  · rename_i hroot
    split at hb
    · rename_i hadmit
      cases hb
      exact (decideSROIQDWithTopBool_iff hadmit).trans
        (p.lowerChainAliases.lowerBottom_sat_iff.trans
          (p.lowerChainAliases_sat_iff.trans
            ((Normalize.normalizeWithDefs_sat_iff hnorm).trans
              (satisfiable_iff_sat p hroot.1)).symm))
    · contradiction
  · contradiction

theorem decideAfterExpandingUniversalRole_unsat_iff {o : Ontology} {b : Bool}
    (h : decideAfterExpandingUniversalRole? o = Option.some b) :
    b = false ↔ ¬ Satisfiable datatypeMap o := by
  rw [← decideAfterExpandingUniversalRole_iff h]
  cases b <;> simp

theorem decideAfterExpandingUniversalRole_extends_aliases {o : Ontology} {b : Bool}
    (h : decideAfterLoweringChainAliases? o = Option.some b) :
    decideAfterExpandingUniversalRole? o = Option.some b := by
  have hiff₁ := decideAfterLoweringChainAliases_iff h
  simp only [decideAfterLoweringChainAliases?, Option.bind_eq_some_iff] at h
  obtain ⟨⟨defs, p⟩, hnorm, rank, hfound, hb⟩ := h
  split at hb
  · rename_i hroot
    split at hb
    · rename_i hadmit
      dsimp only at hfound hroot hadmit
      have hadmit' := Problem.isSROIQD_implies_isSROIQDWithTop hadmit
      have hval : decideAfterExpandingUniversalRole? o = Option.some (decideSROIQDWithTopBool hadmit') := by
        simp [decideAfterExpandingUniversalRole?, hnorm, hfound, hroot, hadmit']
      have hiff₂ := decideAfterExpandingUniversalRole_iff hval
      have heq : decideSROIQDWithTopBool hadmit' = b := by
        cases h1 : decideSROIQDWithTopBool hadmit' <;> cases b <;> simp_all
      simpa [heq] using hval
    · contradiction
  · contradiction

theorem decideAfterExpandingUniversalRole_extends_admitted {o : Ontology} {b : Bool}
    (h : decideAdmittedOntology? o = Option.some b) :
    decideAfterExpandingUniversalRole? o = Option.some b :=
  decideAfterExpandingUniversalRole_extends_aliases (decideAfterLoweringChainAliases_extends h)

theorem decideWithUniversalRole_iff {o : Ontology} {b : Bool}
    (h : decideWithUniversalRole? o = Option.some b) :
    b = true ↔ Satisfiable datatypeMap o :=
  (decideAfterExpandingUniversalRole_iff h).trans
    (RoleHierarchy.eraseTopHeadedChains_sat_iff datatypeMap o)

theorem decideWithUniversalRole_unsat_iff {o : Ontology} {b : Bool}
    (h : decideWithUniversalRole? o = Option.some b) :
    b = false ↔ ¬ Satisfiable datatypeMap o := by
  rw [← decideWithUniversalRole_iff h]
  cases b <;> simp

theorem decideWithUniversalRole_extends_topChains {o : Ontology} {b : Bool}
    (h : RoleHierarchy.decideAfterErasingTopChains? o = Option.some b) :
    decideWithUniversalRole? o = Option.some b :=
  decideAfterExpandingUniversalRole_extends_admitted h

#print axioms freshObjProp_core

#print axioms freshObjProp_not_mem

#print axioms models_withUniversalRole_iff

#print axioms expandTopRestrictions_sat_iff

#print axioms expandTopRestrictions_isSROIQD

#print axioms decideSROIQDWithTopBool_iff

#print axioms decideAfterExpandingUniversalRole_iff

#print axioms decideAfterExpandingUniversalRole_unsat_iff

#print axioms decideAfterExpandingUniversalRole_extends_aliases

#print axioms decideAfterExpandingUniversalRole_extends_admitted

#print axioms decideWithUniversalRole_iff

#print axioms decideWithUniversalRole_unsat_iff

#print axioms decideWithUniversalRole_extends_topChains

end Termination.BlockedForest
end Sabrina.OWL2.SROIQD
