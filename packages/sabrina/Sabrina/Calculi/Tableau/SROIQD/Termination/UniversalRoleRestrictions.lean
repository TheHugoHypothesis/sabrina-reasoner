import Sabrina.Calculi.Tableau.SROIQD.Termination.ChainAliases
import Sabrina.Calculi.Tableau.SROIQD.Termination.TopChainNormalization
import Proofs.Logics.Graded.Semantics
import Proofs.Semantics.SROIQD.Semantics

/-! Verified elimination of universal-role restrictions `∃ owl:topObjectProperty.C`
and `∀ owl:topObjectProperty.C` (including nested occurrences and the inverse
`(owl:topObjectProperty)⁻`) from normalized `SROIQ(D)` problems.

Each innermost universal-role restriction is branched exhaustively over its global
truth value across the entire object domain and replaced by `⊤` or `⊥`:
- `∃ U.C = true`  adds `⊤ ⊑ ∃w.C` for a provably fresh ordinary role `w`,
- `∃ U.C = false` adds `C ⊑ ⊥`,
- `∀ U.C = true`  adds `⊤ ⊑ C`,
- `∀ U.C = false` adds `⊤ ⊑ ∃w.C.dual` for a provably fresh ordinary role `w`.

Expanding a model with a fresh universal role `w` leaves every existing class,
relation, datatype, and named individual (`i.named` / `i.individuals`) intact,
preserving `HasKey` semantics and all other axioms. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank checkRegular findRank)

def boolConcept (b : Bool) : Concept :=
  if b then .top else .bottom

def topRestrictHolds (i : Interpretation datatypeMap) (isSome : Bool) (target : Concept) : Prop :=
  if isSome then ∃ y, holds i y target else ∀ y, holds i y target

def orOpt {α : Type} : Option α → Option α → Option α
  | Option.some x, _ => Option.some x
  | none, b => b

private theorem orOpt_eq_none {α : Type} {a b : Option α} :
    orOpt a b = none ↔ a = none ∧ b = none := by
  cases a <;> simp [orOpt]

theorem orOpt_eq_some {α : Type} {a b : Option α} {x : α} :
    orOpt a b = Option.some x ↔ a = Option.some x ∨ (a = none ∧ b = Option.some x) := by
  cases a <;> simp [orOpt]

def Concept.topRestrictCount : Concept → Nat
  | .conj a b | .disj a b => a.topRestrictCount + b.topRestrictCount
  | .some r c | .all r c =>
    (if r.1 == topObjectProperty then 1 else 0) + c.topRestrictCount
  | .min _ _ c | .max _ _ c => c.topRestrictCount
  | _ => 0

theorem Concept.topRestrictCount_dual (c : Concept) :
    c.dual.topRestrictCount = c.topRestrictCount := by
  induction c with
  | min n _ _ => cases n <;> simp [Concept.dual, Concept.topRestrictCount]
  | dataMin n _ _ => cases n <;> simp [Concept.dual, Concept.topRestrictCount]
  | _ => simp_all [Concept.dual, Concept.topRestrictCount]

/-- Locate an innermost universal-role restriction `(isSome, filler)` inside a concept.
Because recursion descends into fillers before matching an outer restriction, any
returned `filler` satisfies `filler.topRestrictCount = 0`. -/
def Concept.findInnermostTop : Concept → Option (Bool × Concept)
  | .conj a b | .disj a b => orOpt a.findInnermostTop b.findInnermostTop
  | .some r c =>
    orOpt c.findInnermostTop (if r.1 == topObjectProperty then Option.some (true, c) else none)
  | .all r c =>
    orOpt c.findInnermostTop (if r.1 == topObjectProperty then Option.some (false, c) else none)
  | .min _ _ c | .max _ _ c => c.findInnermostTop
  | _ => none

theorem Concept.findInnermostTop_none_iff (c : Concept) :
    c.findInnermostTop = none ↔ c.topRestrictCount = 0 := by
  induction c with
  | top | bottom | lit | nom | self
  | dataSome | dataAll | dataValue | dataMin | dataMax =>
    simp [Concept.findInnermostTop, Concept.topRestrictCount]
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [Concept.findInnermostTop, Concept.topRestrictCount, orOpt_eq_none,
      Nat.add_eq_zero_iff, iha, ihb]
  | some r c ih | all r c ih =>
    simp only [Concept.findInnermostTop, Concept.topRestrictCount, orOpt_eq_none, ih]
    by_cases hr : r.1 == topObjectProperty <;> simp [hr]
  | min n r c ih | max n r c ih =>
    simpa [Concept.findInnermostTop, Concept.topRestrictCount] using ih

theorem Concept.findInnermostTop_target_zero {c : Concept} {isSome : Bool} {target : Concept}
    (h : c.findInnermostTop = Option.some (isSome, target)) :
    target.topRestrictCount = 0 := by
  induction c with
  | top | bottom | lit | nom | self
  | dataSome | dataAll | dataValue | dataMin | dataMax =>
    simp [Concept.findInnermostTop] at h
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [Concept.findInnermostTop, orOpt_eq_some] at h
    rcases h with ha | ⟨_, hb⟩
    · exact iha ha
    · exact ihb hb
  | some r c ih =>
    simp only [Concept.findInnermostTop, orOpt_eq_some] at h
    rcases h with hc | ⟨hnone, hself⟩
    · exact ih hc
    · by_cases hr : r.1 == topObjectProperty
      · simp only [hr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hself
        rw [← hself.2]
        exact (Concept.findInnermostTop_none_iff c).mp hnone
      · simp [hr] at hself
  | all r c ih =>
    simp only [Concept.findInnermostTop, orOpt_eq_some] at h
    rcases h with hc | ⟨hnone, hself⟩
    · exact ih hc
    · by_cases hr : r.1 == topObjectProperty
      · simp only [hr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hself
        rw [← hself.2]
        exact (Concept.findInnermostTop_none_iff c).mp hnone
      · simp [hr] at hself
  | min n r c ih | max n r c ih =>
    exact ih h

/-- Replace every occurrence of the universal-role restriction `(isSome, target)`
(in either forward or inverse orientation) with `boolConcept val`. -/
def Concept.replaceTop : Concept → Bool → Concept → Bool → Concept
  | .conj a b, isSome, target, val =>
    .conj (a.replaceTop isSome target val) (b.replaceTop isSome target val)
  | .disj a b, isSome, target, val =>
    .disj (a.replaceTop isSome target val) (b.replaceTop isSome target val)
  | .some r c, isSome, target, val =>
    if r.1 == topObjectProperty && isSome && c == target then boolConcept val
    else .some r (c.replaceTop isSome target val)
  | .all r c, isSome, target, val =>
    if r.1 == topObjectProperty && !isSome && c == target then boolConcept val
    else .all r (c.replaceTop isSome target val)
  | .min n r c, isSome, target, val => .min n r (c.replaceTop isSome target val)
  | .max n r c, isSome, target, val => .max n r (c.replaceTop isSome target val)
  | c, _, _, _ => c

private theorem topRestrictCount_boolConcept (b : Bool) :
    (boolConcept b).topRestrictCount = 0 := by
  cases b <;> rfl

theorem Concept.topRestrictCount_replaceTop_le (isSome : Bool) (target : Concept)
    (val : Bool) (c : Concept) :
    (c.replaceTop isSome target val).topRestrictCount ≤ c.topRestrictCount := by
  induction c with
  | top | bottom | lit | nom | self
  | dataSome | dataAll | dataValue | dataMin | dataMax =>
    exact Nat.le_refl 0
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [Concept.replaceTop, Concept.topRestrictCount]
    exact Nat.add_le_add iha ihb
  | some r c ih | all r c ih =>
    unfold Concept.replaceTop
    split
    · rw [topRestrictCount_boolConcept]; exact Nat.zero_le _
    · simp only [Concept.topRestrictCount]
      exact Nat.add_le_add_left ih _
  | min n r c ih | max n r c ih =>
    exact ih

theorem Concept.topRestrictCount_replaceTop_lt_of_find {c : Concept}
    {isSome : Bool} {target : Concept} (val : Bool)
    (h : c.findInnermostTop = Option.some (isSome, target)) :
    (c.replaceTop isSome target val).topRestrictCount < c.topRestrictCount := by
  induction c with
  | top | bottom | lit | nom | self
  | dataSome | dataAll | dataValue | dataMin | dataMax =>
    simp [Concept.findInnermostTop] at h
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [Concept.findInnermostTop, orOpt_eq_some] at h
    simp only [Concept.replaceTop, Concept.topRestrictCount]
    rcases h with ha | ⟨_, hb⟩
    · exact Nat.add_lt_add_of_lt_of_le (iha ha)
        (Concept.topRestrictCount_replaceTop_le isSome target val b)
    · exact Nat.add_lt_add_of_le_of_lt
        (Concept.topRestrictCount_replaceTop_le isSome target val a) (ihb hb)
  | some r c ih =>
    simp only [Concept.findInnermostTop, orOpt_eq_some] at h
    unfold Concept.replaceTop
    split
    · rw [topRestrictCount_boolConcept]
      rename_i hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      simp only [Concept.topRestrictCount, hm.1.1, beq_self_eq_true, ↓reduceIte]
      omega
    · rename_i hnm
      rcases h with hc | ⟨_, hself⟩
      · simp only [Concept.topRestrictCount]
        exact Nat.add_lt_add_left (ih hc) _
      · by_cases hr : r.1 == topObjectProperty
        · simp only [hr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hself
          have hcond : (r.1 == topObjectProperty && isSome && c == target) = true := by
            simp [hr, ← hself.1, ← hself.2]
          exact (hnm hcond).elim
        · simp [hr] at hself
  | all r c ih =>
    simp only [Concept.findInnermostTop, orOpt_eq_some] at h
    unfold Concept.replaceTop
    split
    · rw [topRestrictCount_boolConcept]
      rename_i hm
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
      simp only [Concept.topRestrictCount, hm.1.1, beq_self_eq_true, ↓reduceIte]
      omega
    · rename_i hnm
      rcases h with hc | ⟨_, hself⟩
      · simp only [Concept.topRestrictCount]
        exact Nat.add_lt_add_left (ih hc) _
      · by_cases hr : r.1 == topObjectProperty
        · simp only [hr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hself
          have hcond : (r.1 == topObjectProperty && !isSome && c == target) = true := by
            simp [hr, ← hself.1, ← hself.2]
          exact (hnm hcond).elim
        · simp [hr] at hself
  | min n r c ih | max n r c ih =>
    exact ih h

/-! ### 2. Object property inventory, fresh role construction, and model expansion -/

def Concept.objProps : Concept → List IRI
  | .self r _ => [r.1]
  | .conj a b | .disj a b => a.objProps ++ b.objProps
  | .some r c | .all r c | .min _ r c | .max _ r c => r.1 :: c.objProps
  | _ => []

def Problem.objProps (p : Problem) : List IRI :=
  p.root.objProps ++
  p.tbox.flatMap (fun q => q.sub.objProps ++ q.sup.objProps) ++
  p.rules.flatMap (fun rs => [rs.1.1, rs.2.1]) ++
  p.chains.flatMap (fun c => c.head :: c.body.map Prod.fst) ++
  p.chars.reflexive ++
  p.chars.irreflexive ++
  p.chars.asymmetric ++
  p.chars.disjoint.flatMap (fun rs => [rs.1.1, rs.2.1]) ++
  p.keys.flatMap (fun k => k.cls.objProps ++ k.objProps.map Prod.fst) ++
  p.classAssertions.flatMap (fun ac => ac.2.objProps) ++
  p.objAssertions.map (fun rab => rab.1) ++
  p.negObjAssertions.map (fun rab => rab.1)

private def maxStrLen : List String → Nat
  | [] => 0
  | s :: ss => max s.length (maxStrLen ss)

private theorem length_le_maxStrLen {s : String} {ss : List String} (h : s ∈ ss) :
    s.length ≤ maxStrLen ss := by
  induction ss with
  | nil => cases h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

private def padX : Nat → String → String
  | 0, acc => acc
  | n + 1, acc => padX n (acc.push 'x')

private theorem padX_length (n : Nat) (acc : String) :
    (padX n acc).length = acc.length + n := by
  induction n generalizing acc with
  | zero => simp [padX]
  | succ n ih =>
    simp only [padX, ih, String.length_push]
    omega

/-- Construct an ordinary object-property IRI strictly longer than `topObjectProperty`,
`bottomObjectProperty`, and every object property appearing anywhere in `p`. -/
def freshObjProp (p : Problem) : IRI :=
  let forbidden := topObjectProperty :: bottomObjectProperty :: p.objProps
  padX (maxStrLen forbidden + 1) "urn:sabrina:univ:"

theorem freshObjProp_not_mem_forbidden (p : Problem) :
    freshObjProp p ∉ topObjectProperty :: bottomObjectProperty :: p.objProps := by
  intro hmem
  have hle := length_le_maxStrLen hmem
  have hlen : (freshObjProp p).length =
      "urn:sabrina:univ:".length +
      (maxStrLen (topObjectProperty :: bottomObjectProperty :: p.objProps) + 1) :=
    padX_length _ _
  omega

theorem freshObjProp_ne_top (p : Problem) : freshObjProp p ≠ topObjectProperty := by
  intro h
  exact freshObjProp_not_mem_forbidden p (h ▸ List.mem_cons_self ..)

theorem freshObjProp_ne_bottom (p : Problem) : freshObjProp p ≠ bottomObjectProperty := by
  intro h
  exact freshObjProp_not_mem_forbidden p (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem freshObjProp_core (p : Problem) : isCoreObjPropIRI (freshObjProp p) = true := by
  simp [isCoreObjPropIRI, freshObjProp_ne_top p, freshObjProp_ne_bottom p]

/-- Expand an interpretation by making a fresh ordinary object property `w` universal
over `i.Object`. Every other relation, class, datatype, and named individual
(`i.named`, `i.individuals`) is preserved definitionally. -/
def withUniversalRole (i : Interpretation datatypeMap) (w : IRI)
    (hnt : w ≠ topObjectProperty) (hnb : w ≠ bottomObjectProperty) :
    Interpretation datatypeMap :=
  { i with
    objectProperties := fun r x y => if r = w then True else i.objectProperties r x y
    topObjectExt := fun x y => by simp [hnt.symm, i.topObjectExt x y]
    bottomObjectExt := fun x y => by simp [hnb.symm, i.bottomObjectExt x y] }

/-! ### 3. Problem-level innermost universal-role branching and termination -/

def Problem.topRestrictCount (p : Problem) : Nat :=
  p.root.topRestrictCount +
  (p.tbox.map fun q => q.sub.topRestrictCount + q.sup.topRestrictCount).sum +
  (p.keys.map fun k => k.cls.topRestrictCount).sum +
  (p.classAssertions.map fun ac => ac.2.topRestrictCount).sum

def findFirst {α β : Type} (f : α → Option β) : List α → Option β
  | [] => none
  | a :: rest => orOpt (f a) (findFirst f rest)

private theorem findFirst_none_iff {α β : Type} (f : α → Option β) (xs : List α) :
    findFirst f xs = none ↔ ∀ a ∈ xs, f a = none := by
  induction xs with
  | nil => simp [findFirst]
  | cons a rest ih =>
    simp only [findFirst, orOpt_eq_none, ih, List.forall_mem_cons]

theorem findFirst_some_mem {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (h : findFirst f xs = Option.some b) : ∃ a ∈ xs, f a = Option.some b := by
  induction xs with
  | nil => simp [findFirst] at h
  | cons a rest ih =>
    simp only [findFirst, orOpt_eq_some] at h
    rcases h with ha | ⟨_, hr⟩
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · obtain ⟨x, hx, hfx⟩ := ih hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

def Problem.findInnermostTop (p : Problem) : Option (Bool × Concept) :=
  orOpt p.root.findInnermostTop
    (orOpt (findFirst (fun q => orOpt q.sub.findInnermostTop q.sup.findInnermostTop) p.tbox)
      (orOpt (findFirst (fun k => k.cls.findInnermostTop) p.keys)
        (findFirst (fun ac => ac.2.findInnermostTop) p.classAssertions)))

private theorem list_sum_map_eq_zero {α : Type} (f : α → Nat) (xs : List α) :
    (xs.map f).sum = 0 ↔ ∀ a ∈ xs, f a = 0 := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff, ih, List.forall_mem_cons]

private theorem list_sum_map_le {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ a ∈ xs, f a ≤ g a) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem list_sum_map_lt {α : Type} (f g : α → Nat) (xs : List α)
    (hle : ∀ a ∈ xs, f a ≤ g a) {a₀ : α} (ha : a₀ ∈ xs) (hlt : f a₀ < g a₀) :
    (xs.map f).sum < (xs.map g).sum := by
  induction xs with
  | nil => cases ha
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact Nat.add_lt_add_of_lt_of_le hlt
        (list_sum_map_le f g rest fun x hx => hle x (List.mem_cons_of_mem _ hx))
    · exact Nat.add_lt_add_of_le_of_lt (hle a (List.mem_cons_self ..))
        (ih (fun x hx => hle x (List.mem_cons_of_mem _ hx)) hmem)

theorem Problem.findInnermostTop_none_iff (p : Problem) :
    p.findInnermostTop = none ↔ p.topRestrictCount = 0 := by
  simp only [Problem.findInnermostTop, Problem.topRestrictCount, orOpt_eq_none,
    findFirst_none_iff, Concept.findInnermostTop_none_iff, Nat.add_eq_zero_iff,
    list_sum_map_eq_zero]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩,
         fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem Problem.findInnermostTop_target_zero {p : Problem} {isSome : Bool} {target : Concept}
    (h : p.findInnermostTop = Option.some (isSome, target)) :
    target.topRestrictCount = 0 := by
  simp only [Problem.findInnermostTop, orOpt_eq_some] at h
  rcases h with hr | ⟨_, ht | ⟨_, hk | ⟨_, hca⟩⟩⟩
  · exact Concept.findInnermostTop_target_zero hr
  · obtain ⟨q, _, hq⟩ := findFirst_some_mem ht
    rcases orOpt_eq_some.mp hq with hs | ⟨_, hsp⟩
    · exact Concept.findInnermostTop_target_zero hs
    · exact Concept.findInnermostTop_target_zero hsp
  · obtain ⟨k, _, hk'⟩ := findFirst_some_mem hk
    exact Concept.findInnermostTop_target_zero hk'
  · obtain ⟨ac, _, hac⟩ := findFirst_some_mem hca
    exact Concept.findInnermostTop_target_zero hac

def Problem.replaceTop (p : Problem) (isSome : Bool) (target : Concept) (val : Bool) : Problem :=
  { p with
    tbox := p.tbox.map fun q => ⟨q.sub.replaceTop isSome target val, q.sup.replaceTop isSome target val⟩
    keys := p.keys.map fun k => { k with cls := k.cls.replaceTop isSome target val }
    classAssertions := p.classAssertions.map fun (a, c) => (a, c.replaceTop isSome target val)
    root := p.root.replaceTop isSome target val }

/-- Add one global GCI enforcing the assumed truth value `val` of `(isSome, target)`,
using the fresh ordinary role `w` whenever global existence is required. -/
def topConstraintGCI (w : IRI) (isSome : Bool) (target : Concept) (val : Bool) : Inclusion :=
  match isSome, val with
  | true, true => ⟨.top, .some (w, false) target⟩
  | true, false => ⟨target, .bottom⟩
  | false, true => ⟨.top, target⟩
  | false, false => ⟨.top, .some (w, false) target.dual⟩

def Problem.branchTop (p : Problem) (isSome : Bool) (target : Concept) (val : Bool) : Problem :=
  let q := p.replaceTop isSome target val
  let g := topConstraintGCI (freshObjProp p) isSome target val
  { q with tbox := g :: q.tbox }

theorem Problem.branchTop_count_lt {p : Problem} {isSome : Bool} {target : Concept}
    (val : Bool) (h : p.findInnermostTop = Option.some (isSome, target)) :
    (p.branchTop isSome target val).topRestrictCount < p.topRestrictCount := by
  have ht0 : target.topRestrictCount = 0 := Problem.findInnermostTop_target_zero h
  have hnt : (freshObjProp p == topObjectProperty) = false :=
    beq_false_of_ne (freshObjProp_ne_top p)
  have hg0 : (topConstraintGCI (freshObjProp p) isSome target val).sub.topRestrictCount +
      (topConstraintGCI (freshObjProp p) isSome target val).sup.topRestrictCount = 0 := by
    cases isSome <;> cases val <;>
      simp [topConstraintGCI, Concept.topRestrictCount, Concept.topRestrictCount_dual, ht0, hnt]
  have hbranchEq : (p.branchTop isSome target val).topRestrictCount =
      (p.replaceTop isSome target val).topRestrictCount := by
    simp only [Problem.branchTop, Problem.topRestrictCount, List.map_cons, List.sum_cons, hg0]
    omega
  rw [hbranchEq]
  have hrootLe : (p.root.replaceTop isSome target val).topRestrictCount ≤ p.root.topRestrictCount :=
    Concept.topRestrictCount_replaceTop_le isSome target val p.root
  have htboxLe :
      (((p.replaceTop isSome target val).tbox).map fun q => q.sub.topRestrictCount + q.sup.topRestrictCount).sum ≤
      (p.tbox.map fun q => q.sub.topRestrictCount + q.sup.topRestrictCount).sum := by
    simp only [Problem.replaceTop, List.map_map]
    exact list_sum_map_le _ _ p.tbox fun q _ =>
      Nat.add_le_add (Concept.topRestrictCount_replaceTop_le isSome target val q.sub)
        (Concept.topRestrictCount_replaceTop_le isSome target val q.sup)
  have hkeysLe :
      (((p.replaceTop isSome target val).keys).map fun k => k.cls.topRestrictCount).sum ≤
      (p.keys.map fun k => k.cls.topRestrictCount).sum := by
    simp only [Problem.replaceTop, List.map_map]
    exact list_sum_map_le _ _ p.keys fun k _ =>
      Concept.topRestrictCount_replaceTop_le isSome target val k.cls
  have hcaLe :
      (((p.replaceTop isSome target val).classAssertions).map fun ac => ac.2.topRestrictCount).sum ≤
      (p.classAssertions.map fun ac => ac.2.topRestrictCount).sum := by
    simp only [Problem.replaceTop, List.map_map]
    exact list_sum_map_le _ _ p.classAssertions fun ac _ =>
      Concept.topRestrictCount_replaceTop_le isSome target val ac.2
  simp only [Problem.findInnermostTop, orOpt_eq_some] at h
  unfold Problem.topRestrictCount
  rcases h with hr | ⟨_, ht | ⟨_, hk | ⟨_, hca⟩⟩⟩
  · have hlt := Concept.topRestrictCount_replaceTop_lt_of_find val hr
    simp only [Problem.replaceTop] at htboxLe hkeysLe hcaLe ⊢
    omega
  · obtain ⟨q, hq, hqf⟩ := findFirst_some_mem ht
    have hlt :
        (q.sub.replaceTop isSome target val).topRestrictCount +
        (q.sup.replaceTop isSome target val).topRestrictCount <
        q.sub.topRestrictCount + q.sup.topRestrictCount := by
      rcases orOpt_eq_some.mp hqf with hs | ⟨_, hsp⟩
      · exact Nat.add_lt_add_of_lt_of_le (Concept.topRestrictCount_replaceTop_lt_of_find val hs)
          (Concept.topRestrictCount_replaceTop_le isSome target val q.sup)
      · exact Nat.add_lt_add_of_le_of_lt
          (Concept.topRestrictCount_replaceTop_le isSome target val q.sub)
          (Concept.topRestrictCount_replaceTop_lt_of_find val hsp)
    have hsumLt :
        (((p.replaceTop isSome target val).tbox).map fun q => q.sub.topRestrictCount + q.sup.topRestrictCount).sum <
        (p.tbox.map fun q => q.sub.topRestrictCount + q.sup.topRestrictCount).sum := by
      simp only [Problem.replaceTop, List.map_map]
      exact list_sum_map_lt _ _ p.tbox (fun q _ =>
        Nat.add_le_add (Concept.topRestrictCount_replaceTop_le isSome target val q.sub)
          (Concept.topRestrictCount_replaceTop_le isSome target val q.sup)) hq hlt
    simp only [Problem.replaceTop] at hsumLt hkeysLe hcaLe ⊢
    omega
  · obtain ⟨k, hk', hkf⟩ := findFirst_some_mem hk
    have hsumLt :
        (((p.replaceTop isSome target val).keys).map fun k => k.cls.topRestrictCount).sum <
        (p.keys.map fun k => k.cls.topRestrictCount).sum := by
      simp only [Problem.replaceTop, List.map_map]
      exact list_sum_map_lt _ _ p.keys
        (fun k _ => Concept.topRestrictCount_replaceTop_le isSome target val k.cls)
        hk' (Concept.topRestrictCount_replaceTop_lt_of_find val hkf)
    simp only [Problem.replaceTop] at htboxLe hsumLt hcaLe ⊢
    omega
  · obtain ⟨ac, hac, hacf⟩ := findFirst_some_mem hca
    have hsumLt :
        (((p.replaceTop isSome target val).classAssertions).map fun ac => ac.2.topRestrictCount).sum <
        (p.classAssertions.map fun ac => ac.2.topRestrictCount).sum := by
      simp only [Problem.replaceTop, List.map_map]
      exact list_sum_map_lt _ _ p.classAssertions
        (fun ac _ => Concept.topRestrictCount_replaceTop_le isSome target val ac.2)
        hac (Concept.topRestrictCount_replaceTop_lt_of_find val hacf)
    simp only [Problem.replaceTop] at htboxLe hkeysLe hsumLt ⊢
    omega

/-- Exhaustively expand every universal-role restriction in `p` (innermost first)
into a finite list of universal-role-free problems whose disjunction of
satisfiability is equivalent to `p.Sat`. -/
def expandTopRestrictions (p : Problem) : List Problem :=
  match h : p.findInnermostTop with
  | none => [p]
  | Option.some (isSome, target) =>
    have _ : (p.branchTop isSome target true).topRestrictCount < p.topRestrictCount :=
      Problem.branchTop_count_lt true h
    have _ : (p.branchTop isSome target false).topRestrictCount < p.topRestrictCount :=
      Problem.branchTop_count_lt false h
    expandTopRestrictions (p.branchTop isSome target true) ++
      expandTopRestrictions (p.branchTop isSome target false)
termination_by p.topRestrictCount

theorem expandTopRestrictions_noTop (p : Problem) :
    ∀ q ∈ expandTopRestrictions p, q.topRestrictCount = 0 := by
  fun_induction expandTopRestrictions p with
  | case1 p hnone =>
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact (Problem.findInnermostTop_none_iff p).mp hnone
  | case2 p isSome target hsome _ _ ihT ihF =>
    intro q hq
    rcases List.mem_append.mp hq with h1 | h2
    · exact ihT q h1
    · exact ihF q h2

/-! ### 4. Static admission (`isSROIQDWithTop`) and preservation into `isSROIQD` -/

def isObjPropOrTop (r : IRI) : Bool :=
  isCoreObjPropIRI r || r == topObjectProperty

/-- Concepts admitted by `SROIQ(D)` extended with `∃ owl:topObjectProperty.C` and
`∀ owl:topObjectProperty.C` (forward or inverse). Non-simple uses of
`owl:topObjectProperty` (`self`, `min`, `max`) remain excluded. -/
def Concept.isSROIQDWithTop : Concept → Bool
  | .top | .bottom => true
  | .lit a _ => isCoreClassIRI a
  | .nom _ _ => true
  | .self r _ => isCoreObjPropIRI r.1
  | .conj a b | .disj a b => a.isSROIQDWithTop && b.isSROIQDWithTop
  | .some r c | .all r c => isObjPropOrTop r.1 && c.isSROIQDWithTop
  | .min _ r c | .max _ r c => isCoreObjPropIRI r.1 && c.isSROIQDWithTop
  | .dataSome dp d | .dataAll dp d | .dataMin _ dp d | .dataMax _ dp d =>
    isCoreDataPropIRI dp && d.isSROIQD
  | .dataValue dp l _ =>
    isCoreDataPropIRI dp && (Sabrina.OWL2.Datatypes.decodeLiteral l).isSome

theorem Concept.isSROIQDWithTop_dual (c : Concept) :
    c.dual.isSROIQDWithTop = c.isSROIQDWithTop := by
  induction c with
  | min n _ _ => cases n <;> simp [Concept.dual, Concept.isSROIQDWithTop]
  | dataMin n _ _ => cases n <;> simp [Concept.dual, Concept.isSROIQDWithTop]
  | _ => simp_all [Concept.dual, Concept.isSROIQDWithTop]

theorem Concept.isSROIQD_of_isSROIQDWithTop_zero {c : Concept}
    (h : c.isSROIQDWithTop = true) (hz : c.topRestrictCount = 0) :
    c.isSROIQD = true := by
  induction c with
  | top | bottom | lit | nom | self
  | dataSome | dataAll | dataValue | dataMin | dataMax => exact h
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [Concept.isSROIQDWithTop, Bool.and_eq_true] at h
    simp only [Concept.topRestrictCount, Nat.add_eq_zero_iff] at hz
    simp only [Concept.isSROIQD, Bool.and_eq_true]
    exact ⟨iha h.1 hz.1, ihb h.2 hz.2⟩
  | some r c ih | all r c ih =>
    simp only [Concept.isSROIQDWithTop, isObjPropOrTop, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [Concept.topRestrictCount, Nat.add_eq_zero_iff] at hz
    have hnt : (r.1 == topObjectProperty) = false := by
      cases hq : r.1 == topObjectProperty
      · rfl
      · simp [hq] at hz
    have hcore : isCoreObjPropIRI r.1 = true := by
      rcases h.1 with hc | ht
      · exact hc
      · rw [hnt] at ht; cases ht
    simp only [Concept.isSROIQD, Bool.and_eq_true]
    exact ⟨hcore, ih h.2 hz.2⟩
  | min n r c ih | max n r c ih =>
    simp only [Concept.isSROIQDWithTop, Concept.isSROIQD, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2 hz⟩

theorem Concept.isSROIQDWithTop_replaceTop {c : Concept} {isSome : Bool} {target : Concept}
    (val : Bool) (h : c.isSROIQDWithTop = true) :
    (c.replaceTop isSome target val).isSROIQDWithTop = true := by
  induction c with
  | top | bottom | lit | nom | self
  | dataSome | dataAll | dataValue | dataMin | dataMax => exact h
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [Concept.isSROIQDWithTop, Bool.and_eq_true] at h
    simp only [Concept.replaceTop, Concept.isSROIQDWithTop, Bool.and_eq_true]
    exact ⟨iha h.1, ihb h.2⟩
  | some r c ih | all r c ih =>
    simp only [Concept.isSROIQDWithTop, Bool.and_eq_true] at h
    unfold Concept.replaceTop
    split
    · cases val <;> rfl
    · simp only [Concept.isSROIQDWithTop, Bool.and_eq_true]
      exact ⟨h.1, ih h.2⟩
  | min n r c ih | max n r c ih =>
    simp only [Concept.isSROIQDWithTop, Bool.and_eq_true] at h
    simp only [Concept.replaceTop, Concept.isSROIQDWithTop, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

theorem Concept.findInnermostTop_isSROIQDWithTop {c : Concept} {isSome : Bool} {target : Concept}
    (h : c.isSROIQDWithTop = true) (hf : c.findInnermostTop = Option.some (isSome, target)) :
    target.isSROIQDWithTop = true := by
  induction c with
  | top | bottom | lit | nom | self
  | dataSome | dataAll | dataValue | dataMin | dataMax =>
    simp [Concept.findInnermostTop] at hf
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [Concept.isSROIQDWithTop, Bool.and_eq_true] at h
    simp only [Concept.findInnermostTop, orOpt_eq_some] at hf
    rcases hf with ha | ⟨_, hb⟩
    · exact iha h.1 ha
    · exact ihb h.2 hb
  | some r c ih | all r c ih =>
    simp only [Concept.isSROIQDWithTop, Bool.and_eq_true] at h
    simp only [Concept.findInnermostTop, orOpt_eq_some] at hf
    rcases hf with hc | ⟨_, hself⟩
    · exact ih h.2 hc
    · by_cases hr : r.1 == topObjectProperty
      · simp only [hr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hself
        exact hself.2 ▸ h.2
      · simp [hr] at hself
  | min n r c ih | max n r c ih =>
    simp only [Concept.isSROIQDWithTop, Bool.and_eq_true] at h
    exact ih h.2 hf

theorem Concept.countedRoles_dual (c : Concept) : c.dual.countedRoles = c.countedRoles := by
  induction c with
  | min n _ _ => cases n <;> simp [Concept.dual, Concept.countedRoles]
  | dataMin n _ _ => cases n <;> simp [Concept.dual, Concept.countedRoles]
  | _ => simp_all [Concept.dual, Concept.countedRoles]

theorem Concept.countedRoles_replaceTop_subset (isSome : Bool) (target : Concept)
    (val : Bool) (c : Concept) :
    ∀ r ∈ (c.replaceTop isSome target val).countedRoles, r ∈ c.countedRoles := by
  induction c with
  | top | bottom | lit | nom | self
  | dataSome | dataAll | dataValue | dataMin | dataMax =>
    intro r hr; exact hr
  | conj a b iha ihb | disj a b iha ihb =>
    intro r hr
    simp only [Concept.replaceTop, Concept.countedRoles, List.mem_append] at hr ⊢
    exact hr.elim (Or.inl ∘ iha r) (Or.inr ∘ ihb r)
  | some r c ih | all r c ih =>
    intro s hs
    unfold Concept.replaceTop at hs
    split at hs
    · cases val <;> simp [boolConcept, Concept.countedRoles] at hs
    · exact ih s hs
  | min n r c ih | max n r c ih =>
    intro s hs
    simp only [Concept.replaceTop, Concept.countedRoles, List.mem_cons] at hs ⊢
    exact hs.elim Or.inl (Or.inr ∘ ih s)

theorem Concept.findInnermostTop_countedRoles_subset {c : Concept}
    {isSome : Bool} {target : Concept}
    (hf : c.findInnermostTop = Option.some (isSome, target)) :
    ∀ r ∈ target.countedRoles, r ∈ c.countedRoles := by
  induction c with
  | top | bottom | lit | nom | self
  | dataSome | dataAll | dataValue | dataMin | dataMax =>
    simp [Concept.findInnermostTop] at hf
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [Concept.findInnermostTop, orOpt_eq_some] at hf
    intro r hr
    simp only [Concept.countedRoles, List.mem_append]
    rcases hf with ha | ⟨_, hb⟩
    · exact Or.inl (iha ha r hr)
    · exact Or.inr (ihb hb r hr)
  | some r c ih | all r c ih =>
    simp only [Concept.findInnermostTop, orOpt_eq_some] at hf
    intro s hs
    rcases hf with hc | ⟨_, hself⟩
    · exact ih hc s hs
    · by_cases hr : r.1 == topObjectProperty
      · simp only [hr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hself
        exact hself.2 ▸ hs
      · simp [hr] at hself
  | min n r c ih | max n r c ih =>
    intro s hs
    simp only [Concept.countedRoles, List.mem_cons]
    exact Or.inr (ih hf s hs)

/-- `Problem` admission extending `Problem.isSROIQD` with `∃ owl:topObjectProperty.C`
and `∀ owl:topObjectProperty.C` in class expressions. -/
def Problem.isSROIQDWithTop (p : Problem) (rank : Rank) : Bool :=
  p.root.isSROIQDWithTop &&
  p.tbox.all (fun q => q.sub.isSROIQDWithTop && q.sup.isSROIQDWithTop) &&
  p.rules.all (fun (r, s) => isCoreObjPropIRI r.1 && isCoreObjPropIRI s.1) &&
  p.chains.all (fun c => isCoreObjPropIRI c.head && c.bodyNames.all isCoreObjPropIRI) &&
  p.chars.reflexive.all isCoreObjPropIRI &&
  p.chars.irreflexive.all isCoreObjPropIRI &&
  p.chars.asymmetric.all isCoreObjPropIRI &&
  p.chars.disjoint.all (fun (r, s) => isCoreObjPropIRI r.1 && isCoreObjPropIRI s.1) &&
  p.classAssertions.all (fun (_, c) => c.isSROIQDWithTop) &&
  p.objAssertions.all (fun (r, _, _) => isCoreObjPropIRI r) &&
  p.negObjAssertions.all (fun (r, _, _) => isCoreObjPropIRI r) &&
  p.keys.all (fun k => k.cls.isSROIQDWithTop && k.objProps.all (fun r => isCoreObjPropIRI r.1) && k.dataProps.all isCoreDataPropIRI) &&
  p.subData.all (fun (r, s) => isCoreDataPropIRI r && isCoreDataPropIRI s) &&
  p.disjointData.all (fun (r, s) => isCoreDataPropIRI r && isCoreDataPropIRI s) &&
  p.funcData.all isCoreDataPropIRI &&
  p.dataRanges.all (fun (r, d) => isCoreDataPropIRI r && d.isSROIQD) &&
  p.dataAssertions.all (fun (r, _, l) => isCoreDataPropIRI r && (Sabrina.OWL2.Datatypes.decodeLiteral l).isSome) &&
  p.negDataAssertions.all (fun (r, _, l) => isCoreDataPropIRI r && (Sabrina.OWL2.Datatypes.decodeLiteral l).isSome) &&
  p.checkSimple && checkRegular rank p.rules p.chains

theorem Problem.isSROIQD_of_isSROIQDWithTop_zero {p : Problem} {rank : Rank}
    (h : p.isSROIQDWithTop rank = true) (hz : p.topRestrictCount = 0) :
    p.isSROIQD rank = true := by
  simp only [Problem.topRestrictCount, Nat.add_eq_zero_iff, list_sum_map_eq_zero] at hz
  obtain ⟨⟨⟨hzRoot, hzTbox⟩, hzKeys⟩, hzCA⟩ := hz
  simp only [Problem.isSROIQD, Problem.isSROIQDWithTop, Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Concept.isSROIQD_of_isSROIQDWithTop_zero
      h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 hzRoot,
    fun q hq =>
      ⟨Concept.isSROIQD_of_isSROIQDWithTop_zero (h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 q hq).1 (hzTbox q hq).1,
       Concept.isSROIQD_of_isSROIQDWithTop_zero (h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 q hq).2 (hzTbox q hq).2⟩⟩,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    fun ac hac => Concept.isSROIQD_of_isSROIQDWithTop_zero (h.1.1.1.1.1.1.1.1.1.1.1.2 ac hac) (hzCA ac hac)⟩,
    h.1.1.1.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.1.1.1.2⟩,
    fun k hk => ⟨⟨Concept.isSROIQD_of_isSROIQDWithTop_zero (h.1.1.1.1.1.1.1.1.2 k hk).1.1 (hzKeys k hk),
      (h.1.1.1.1.1.1.1.1.2 k hk).1.2⟩, (h.1.1.1.1.1.1.1.1.2 k hk).2⟩⟩,
    h.1.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.1.2⟩,
    h.1.1.1.1.1.2⟩,
    h.1.1.1.1.2⟩,
    h.1.1.1.2⟩,
    h.1.1.2⟩,
    h.1.2⟩,
    h.2⟩

private theorem Problem.findInnermostTop_countedRoles_subset {p : Problem}
    {isSome : Bool} {target : Concept}
    (hf : p.findInnermostTop = Option.some (isSome, target)) :
    ∀ r ∈ target.countedRoles, r ∈ p.simpleRoles := by
  intro r hr
  simp only [Problem.findInnermostTop, orOpt_eq_some] at hf
  simp only [Problem.simpleRoles, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
  rcases hf with hroot | ⟨_, ht | ⟨_, hk | ⟨_, hca⟩⟩⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Concept.findInnermostTop_countedRoles_subset hroot r hr)))))
  · obtain ⟨q, hq, hqf⟩ := findFirst_some_mem ht
    have hqm : r ∈ q.sub.countedRoles ∨ r ∈ q.sup.countedRoles := by
      rcases orOpt_eq_some.mp hqf with hs | ⟨_, hsp⟩
      · exact Or.inl (Concept.findInnermostTop_countedRoles_subset hs r hr)
      · exact Or.inr (Concept.findInnermostTop_countedRoles_subset hsp r hr)
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨q, hq, hqm⟩))))
  · obtain ⟨k, hk', hkf⟩ := findFirst_some_mem hk
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hk', Concept.findInnermostTop_countedRoles_subset hkf r hr⟩)))
  · obtain ⟨ac, hac, hacf⟩ := findFirst_some_mem hca
    exact Or.inl (Or.inl (Or.inr ⟨ac, hac, Concept.findInnermostTop_countedRoles_subset hacf r hr⟩))

private theorem Problem.branchTop_simpleRoles_subset {p : Problem}
    {isSome : Bool} {target : Concept} (val : Bool)
    (hf : p.findInnermostTop = Option.some (isSome, target)) :
    ∀ r ∈ (p.branchTop isSome target val).simpleRoles, r ∈ p.simpleRoles := by
  intro r hr
  have hgSub :
      ∀ s ∈ (topConstraintGCI (freshObjProp p) isSome target val).sub.countedRoles ++
            (topConstraintGCI (freshObjProp p) isSome target val).sup.countedRoles,
      s ∈ p.simpleRoles := by
    intro s hs
    have hst : s ∈ target.countedRoles := by
      cases isSome <;> cases val <;>
        simp [topConstraintGCI, Concept.countedRoles, Concept.countedRoles_dual] at hs <;>
        exact hs
    exact Problem.findInnermostTop_countedRoles_subset hf s hst
  simp only [Problem.branchTop, Problem.replaceTop, Problem.simpleRoles,
    List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons] at hr ⊢
  rcases hr with ((((hroot | ht) | hk) | hca) | hnamed) | hdisj
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Concept.countedRoles_replaceTop_subset isSome target val p.root r hroot)))))
  · rcases ht with ⟨q, hq, hqr⟩
    rcases hq with rfl | hqmem
    · have hmem := hgSub r (List.mem_append.mpr hqr)
      simp only [Problem.simpleRoles, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
        List.mem_map, List.mem_cons] at hmem
      exact hmem
    · rcases hqmem with ⟨q₀, hq₀, rfl⟩
      have hsub : r ∈ q₀.sub.countedRoles ∨ r ∈ q₀.sup.countedRoles :=
        hqr.elim
          (Or.inl ∘ Concept.countedRoles_replaceTop_subset isSome target val q₀.sub r)
          (Or.inr ∘ Concept.countedRoles_replaceTop_subset isSome target val q₀.sup r)
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨q₀, hq₀, hsub⟩))))
  · rcases hk with ⟨k, ⟨k₀, hk₀, rfl⟩, hkr⟩
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k₀, hk₀,
      Concept.countedRoles_replaceTop_subset isSome target val k₀.cls r hkr⟩)))
  · rcases hca with ⟨ac, ⟨ac₀, hac₀, rfl⟩, hacr⟩
    exact Or.inl (Or.inl (Or.inr ⟨ac₀, hac₀,
      Concept.countedRoles_replaceTop_subset isSome target val ac₀.2 r hacr⟩))
  · exact Or.inl (Or.inr hnamed)
  · exact Or.inr hdisj

theorem Problem.branchTop_isSROIQDWithTop {p : Problem} {rank : Rank}
    {isSome : Bool} {target : Concept} (val : Bool)
    (h : p.isSROIQDWithTop rank = true)
    (hf : p.findInnermostTop = Option.some (isSome, target)) :
    (p.branchTop isSome target val).isSROIQDWithTop rank = true := by
  have hsimple : (p.branchTop isSome target val).checkSimple = true := by
    have hpSimple : p.checkSimple = true := by
      simp only [Problem.isSROIQDWithTop, Bool.and_eq_true] at h
      exact h.1.2
    rw [Problem.checkSimple_iff] at hpSimple ⊢
    intro r hr
    exact hpSimple r (Problem.branchTop_simpleRoles_subset val hf r hr)
  simp only [Problem.isSROIQDWithTop, Bool.and_eq_true, List.all_eq_true] at h
  have htarget : target.isSROIQDWithTop = true := by
    simp only [Problem.findInnermostTop, orOpt_eq_some] at hf
    rcases hf with hr | ⟨_, ht | ⟨_, hk | ⟨_, hca⟩⟩⟩
    · exact Concept.findInnermostTop_isSROIQDWithTop
        h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 hr
    · obtain ⟨q, hq, hqf⟩ := findFirst_some_mem ht
      have hqt := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 q hq
      rcases orOpt_eq_some.mp hqf with hs | ⟨_, hsp⟩
      · exact Concept.findInnermostTop_isSROIQDWithTop hqt.1 hs
      · exact Concept.findInnermostTop_isSROIQDWithTop hqt.2 hsp
    · obtain ⟨k, hk', hkf⟩ := findFirst_some_mem hk
      exact Concept.findInnermostTop_isSROIQDWithTop
        (h.1.1.1.1.1.1.1.1.2 k hk').1.1 hkf
    · obtain ⟨ac, hac, hacf⟩ := findFirst_some_mem hca
      exact Concept.findInnermostTop_isSROIQDWithTop
        (h.1.1.1.1.1.1.1.1.1.1.1.2 ac hac) hacf
  have hgOk :
      (topConstraintGCI (freshObjProp p) isSome target val).sub.isSROIQDWithTop = true ∧
      (topConstraintGCI (freshObjProp p) isSome target val).sup.isSROIQDWithTop = true := by
    have hwCore : isObjPropOrTop (freshObjProp p) = true := by
      simp [isObjPropOrTop, freshObjProp_core p]
    cases isSome <;> cases val <;>
      simp [topConstraintGCI, Concept.isSROIQDWithTop, Concept.isSROIQDWithTop_dual,
        hwCore, htarget]
  simp only [Problem.isSROIQDWithTop, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact Concept.isSROIQDWithTop_replaceTop val h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  · intro q hq
    simp only [Problem.branchTop, Problem.replaceTop, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨q₀, hq₀, rfl⟩
    · exact hgOk
    · have hq0 := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 q₀ hq₀
      exact ⟨Concept.isSROIQDWithTop_replaceTop val hq0.1,
             Concept.isSROIQDWithTop_replaceTop val hq0.2⟩
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
  · intro ac hac
    simp only [Problem.branchTop, Problem.replaceTop, List.mem_map] at hac
    obtain ⟨ac₀, hac₀, rfl⟩ := hac
    exact Concept.isSROIQDWithTop_replaceTop val (h.1.1.1.1.1.1.1.1.1.1.1.2 ac₀ hac₀)
  · exact h.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.2
  · intro k hk
    simp only [Problem.branchTop, Problem.replaceTop, List.mem_map] at hk
    obtain ⟨k₀, hk₀, rfl⟩ := hk
    have hk0 := h.1.1.1.1.1.1.1.1.2 k₀ hk₀
    exact ⟨⟨Concept.isSROIQDWithTop_replaceTop val hk0.1.1, hk0.1.2⟩, hk0.2⟩
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact hsimple
  · exact h.2

theorem expandTopRestrictions_isSROIQDWithTop {p : Problem} {rank : Rank}
    (h : p.isSROIQDWithTop rank = true) :
    ∀ q ∈ expandTopRestrictions p, q.isSROIQDWithTop rank = true := by
  fun_induction expandTopRestrictions p with
  | case1 p hnone =>
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact h
  | case2 p isSome target hsome _ _ ihT ihF =>
    intro q hq
    rcases List.mem_append.mp hq with h1 | h2
    · exact ihT (Problem.branchTop_isSROIQDWithTop true h hsome) q h1
    · exact ihF (Problem.branchTop_isSROIQDWithTop false h hsome) q h2

theorem expandTopRestrictions_isSROIQD {p : Problem} {rank : Rank}
    (h : p.isSROIQDWithTop rank = true) :
    ∀ q ∈ expandTopRestrictions p, q.isSROIQD rank = true := fun q hq =>
  Problem.isSROIQD_of_isSROIQDWithTop_zero
    (expandTopRestrictions_isSROIQDWithTop h q hq)
    (expandTopRestrictions_noTop p q hq)

namespace Termination.BlockedForest

/-- Fuel-free verified decision procedure for `SROIQ(D)` extended with nested
`∃ owl:topObjectProperty.C` and `∀ owl:topObjectProperty.C` (forward and inverse). -/
def decideSROIQDWithTopBool {rank : Rank} {p : Problem}
    (h : p.isSROIQDWithTop rank = true) : Bool :=
  (expandTopRestrictions p).attach.any fun ⟨q, hq⟩ =>
    decideSROIQDBool (expandTopRestrictions_isSROIQD h q hq)

/-- Opt-in decision adapter extending `decideAfterLoweringChainAliases?` (and
`decideAdmittedOntology?`) with universal-role class restrictions. -/
def decideAfterExpandingUniversalRole? (o : Ontology) : Option Bool :=
  (Normalize.normalizeWithDefs o).bind fun (_, p) =>
    let q := p.lowerChainAliases
    (findRank q.rules q.chains).bind fun rank =>
      if p.root = .top ∧ p.checkSimple = true then
        if h : q.lowerBottom.isSROIQDWithTop rank = true then
          Option.some (decideSROIQDWithTopBool h)
        else none
      else none

/-- Combined verified decision adapter: erases tautological top-headed chains,
lowers recursive chain aliases, eliminates bottom properties, and exhaustively
expands universal-role class restrictions before running the fuel-free solver. -/
def decideWithUniversalRole? (o : Ontology) : Option Bool :=
  decideAfterExpandingUniversalRole? (RoleHierarchy.eraseTopHeadedChains o)

end Termination.BlockedForest
end Sabrina.OWL2.SROIQD
