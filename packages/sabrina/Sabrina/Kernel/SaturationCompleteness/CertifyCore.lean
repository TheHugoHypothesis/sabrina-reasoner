import Sabrina.Kernel.SaturationCompleteness.ModelTheorem

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

/-! ### 8. Certified closure checking & combined soundness/completeness headlines -/

/-! #### 8.1 Executable check combinators -/

def allRangeAux (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i => if f i then allRangeAux f rem (i + 1) else false

def allRange (n : Nat) (f : Nat → Bool) : Bool :=
  allRangeAux f n 0

theorem allRangeAux_sound (f : Nat → Bool) (rem i : Nat)
    (h : allRangeAux f rem i = true) :
    ∀ k, i ≤ k → k < i + rem → f k = true := by
  induction rem generalizing i with
  | zero => intro k h1 h2; omega
  | succ rem ih =>
    intro k h1 h2
    unfold allRangeAux at h
    cases hfi : f i with
    | false => rw [hfi] at h; simp at h
    | true =>
      rw [hfi] at h; simp only [↓reduceIte] at h
      by_cases hk : k = i
      · subst hk; exact hfi
      · exact ih (i + 1) h k (by omega) (by omega)

theorem allRange_sound {n : Nat} {f : Nat → Bool}
    (h : allRange n f = true) : ∀ i, i < n → f i = true :=
  fun i hi => allRangeAux_sound f n 0 h i (Nat.zero_le i) (by omega)

/-- Parallel 8-way range check above threshold `thresh`, kernel-proved sound. -/
@[inline] def parAllRangeAt (thresh n : Nat) (f : Nat → Bool) : Bool :=
  if n < thresh then allRange n f
  else
    let c := n / 8
    let t1 := Task.spawn fun _ => allRangeAux f c 0
    let t2 := Task.spawn fun _ => allRangeAux f c c
    let t3 := Task.spawn fun _ => allRangeAux f c (2 * c)
    let t4 := Task.spawn fun _ => allRangeAux f c (3 * c)
    let t5 := Task.spawn fun _ => allRangeAux f c (4 * c)
    let t6 := Task.spawn fun _ => allRangeAux f c (5 * c)
    let t7 := Task.spawn fun _ => allRangeAux f c (6 * c)
    let r8 := allRangeAux f (n - 7 * c) (7 * c)
    t1.get && t2.get && t3.get && t4.get && t5.get && t6.get && t7.get && r8

theorem parAllRangeAt_sound {thresh n : Nat} {f : Nat → Bool} (h : parAllRangeAt thresh n f = true) :
    ∀ k, k < n → f k = true := by
  unfold parAllRangeAt at h
  by_cases hlt : n < thresh
  · rw [ite_eq_left hlt] at h; exact allRange_sound h
  · rw [ite_eq_right hlt] at h
    simp only [Task.spawn, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    intro k hk
    by_cases hk1 : k < n / 8
    · exact allRangeAux_sound f (n / 8) 0 h1 k (by omega) (by omega)
    · by_cases hk2 : k < 2 * (n / 8)
      · exact allRangeAux_sound f (n / 8) (n / 8) h2 k (by omega) (by omega)
      · by_cases hk3 : k < 3 * (n / 8)
        · exact allRangeAux_sound f (n / 8) (2 * (n / 8)) h3 k (by omega) (by omega)
        · by_cases hk4 : k < 4 * (n / 8)
          · exact allRangeAux_sound f (n / 8) (3 * (n / 8)) h4 k (by omega) (by omega)
          · by_cases hk5 : k < 5 * (n / 8)
            · exact allRangeAux_sound f (n / 8) (4 * (n / 8)) h5 k (by omega) (by omega)
            · by_cases hk6 : k < 6 * (n / 8)
              · exact allRangeAux_sound f (n / 8) (5 * (n / 8)) h6 k (by omega) (by omega)
              · by_cases hk7 : k < 7 * (n / 8)
                · exact allRangeAux_sound f (n / 8) (6 * (n / 8)) h7 k (by omega) (by omega)
                · exact allRangeAux_sound f (n - 7 * (n / 8)) (7 * (n / 8)) h8 k (by omega) (by omega)

/-- Parallel 8-way range check for large graphs (`n ≥ 2048`), kernel-proved sound. -/
@[inline] def parAllRangeC (n : Nat) (f : Nat → Bool) : Bool :=
  parAllRangeAt 2048 n f

theorem parAllRangeC_sound {n : Nat} {f : Nat → Bool} (h : parAllRangeC n f = true) :
    ∀ k, k < n → f k = true :=
  parAllRangeAt_sound h

@[inline] def allHashSet {α : Type} [BEq α] [Hashable α]
    (s : Std.HashSet α) (f : α → Bool) : Bool :=
  s.fold (fun acc x => acc && f x) true

private theorem foldl_and_true {α : Type} (l : List α) (f : α → Bool) (init : Bool)
    (h : l.foldl (fun acc x => acc && f x) init = true) :
    init = true ∧ ∀ x ∈ l, f x = true := by
  induction l generalizing init with
  | nil => exact ⟨h, fun _ hx => by simp at hx⟩
  | cons a rest ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨h1, hrest⟩ := ih (init && f a) h
    obtain ⟨hi, ha⟩ := Bool.and_eq_true_iff.mp h1
    refine ⟨hi, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ha
    · exact hrest x hmem

theorem allHashSet_sound {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {s : Std.HashSet α} {f : α → Bool} (h : allHashSet s f = true) :
    ∀ x ∈ s, f x = true := by
  unfold allHashSet at h
  rw [Std.HashSet.fold_eq_foldl_toList] at h
  have hall := (foldl_and_true s.toList f true h).2
  exact fun x hx => hall x (Std.HashSet.mem_toList.mpr hx)

@[inline] def allHashMap {κ ν : Type} [BEq κ] [Hashable κ]
    (m : Std.HashMap κ ν) (f : κ → ν → Bool) : Bool :=
  m.fold (fun acc k v => acc && f k v) true

theorem allHashMap_sound {κ ν : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    {m : Std.HashMap κ ν} {f : κ → ν → Bool} (h : allHashMap m f = true) :
    ∀ k v, m[k]? = some v → f k v = true := by
  unfold allHashMap at h
  rw [Std.HashMap.fold_eq_foldl_toList] at h
  have hall := (foldl_and_true m.toList (fun kv => f kv.1 kv.2) true h).2
  exact fun k v hget => hall (k, v) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget)

/-- Parallel 8-way `HashSet` check (above 512 entries), kernel-proved sound. -/
@[inline] def parAllHashSet {α : Type} [BEq α] [Hashable α]
    (s : Std.HashSet α) (f : α → Bool) : Bool :=
  if s.size < 512 then allHashSet s f
  else
    let arr := s.toArray
    parAllRangeAt 512 arr.size fun i =>
      match arr[i]? with
      | some x => f x
      | none => true

theorem parAllHashSet_sound {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {s : Std.HashSet α} {f : α → Bool} (h : parAllHashSet s f = true) :
    ∀ x ∈ s, f x = true := by
  unfold parAllHashSet at h
  by_cases hlt : s.size < 512
  · rw [ite_eq_left hlt] at h; exact allHashSet_sound h
  · rw [ite_eq_right hlt] at h
    intro x hx
    have hmemL : x ∈ s.toArray.toList := by
      rw [Std.HashSet.toList_toArray]; exact Std.HashSet.mem_toList.mpr hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmemL
    have hiA : i < s.toArray.size := hi
    have h1 := parAllRangeAt_sound h i hiA
    rw [Array.getElem?_eq_getElem hiA] at h1
    exact h1

/-- Parallel 8-way `HashMap` check (above 8 entries), kernel-proved sound. -/
@[inline] def parAllHashMap {κ ν : Type} [BEq κ] [Hashable κ]
    (m : Std.HashMap κ ν) (f : κ → ν → Bool) : Bool :=
  if m.size < 8 then allHashMap m f
  else
    let arr := m.toArray
    parAllRangeAt 8 arr.size fun i =>
      match arr[i]? with
      | some kv => f kv.1 kv.2
      | none => true

theorem parAllHashMap_sound {κ ν : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    {m : Std.HashMap κ ν} {f : κ → ν → Bool} (h : parAllHashMap m f = true) :
    ∀ k v, m[k]? = some v → f k v = true := by
  unfold parAllHashMap at h
  by_cases hlt : m.size < 8
  · rw [ite_eq_left hlt] at h; exact allHashMap_sound h
  · rw [ite_eq_right hlt] at h
    intro k v hget
    have hmemL : (k, v) ∈ m.toArray.toList := by
      rw [Std.HashMap.toList_toArray]
      exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmemL
    have hiA : i < m.toArray.size := hi
    have h1 := parAllRangeAt_sound h i hiA
    rw [Array.getElem?_eq_getElem hiA] at h1
    have heq' : m.toArray[i] = (k, v) := heq
    rw [heq'] at h1
    exact h1

/-- Build a `Std.HashSet` indexing an array's elements for O(1) verified membership checks. -/
def arrayContainsSetC {α : Type} [BEq α] [Hashable α] (a : Array α) : Std.HashSet α :=
  a.foldl (fun s x => s.insert x) {}

theorem mem_of_arrayContainsSetC {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {a : Array α} {x : α} (h : (arrayContainsSetC a).contains x = true) : x ∈ a.toList := by
  unfold arrayContainsSetC at h
  have hmem : x ∈ a.foldl (fun s y => s.insert y) ({} : Std.HashSet α) :=
    Std.HashSet.contains_iff_mem.mp h
  rw [← Array.foldl_toList] at hmem
  have haux : ∀ (l : List α) (s : Std.HashSet α),
      x ∈ l.foldl (fun s y => s.insert y) s → x ∈ s ∨ x ∈ l := by
    intro l
    induction l with
    | nil => intro s hs; exact .inl hs
    | cons hd tl ih =>
      intro s hs
      simp only [List.foldl_cons] at hs
      rcases ih _ hs with hhd | htl
      · rcases Std.HashSet.mem_insert.mp hhd with hbeq | hs'
        · exact .inr (List.mem_cons.mpr (.inl (beq_iff_eq.mp hbeq).symm))
        · exact .inl hs'
      · exact .inr (List.mem_cons_of_mem hd htl)
  rcases haux a.toList {} hmem with h0 | h1
  · exact absurd h0 (by simp)
  · exact h1

private theorem array_mem_toList_iff {α : Type} {a : Array α} {x : α} :
    x ∈ a.toList ↔ ∃ (i : Nat) (h : i < a.size), a[i] = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simpa using hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simpa using hi, rfl⟩

theorem array_all_sound {α : Type} {a : Array α} {f : α → Bool}
    (h : a.all f = true) : ∀ x ∈ a.toList, f x = true := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := array_mem_toList_iff.mp hx
  exact (Array.all_eq_true.mp h) i hi

theorem not_mem_of_hashSet_isEmpty {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {s : Std.HashSet α} (h : s.isEmpty = true) : ∀ x, x ∉ s :=
  Std.HashSet.isEmpty_iff_forall_not_mem.mp h

private theorem hashSet_ofArray_mem {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (a : Array α) {x : α}
    (h : x ∈ a.foldl (fun (s : Std.HashSet α) y => s.insert y) {}) :
    x ∈ a.toList := by
  have hgen : ∀ (l : List α) (s : Std.HashSet α),
      x ∈ l.foldl (fun (acc : Std.HashSet α) y => acc.insert y) s →
      x ∈ s ∨ x ∈ l := by
    intro l
    induction l with
    | nil => intro s hx; exact .inl hx
    | cons y rest ih =>
      intro s hx
      simp only [List.foldl_cons] at hx
      rcases ih (s.insert y) hx with h1 | h2
      · rcases Std.HashSet.mem_insert.mp h1 with hbeq | h0
        · exact .inr (beq_iff_eq.mp hbeq ▸ List.mem_cons_self ..)
        · exact .inl h0
      · exact .inr (List.mem_cons_of_mem y h2)
  rw [← Array.foldl_toList] at h
  rcases hgen a.toList {} h with hem | hmem
  · simp at hem
  · exact hmem

def isActive (st : State) (crit : Array Bool) (v : Nat) : Bool :=
  decide (v < st.rep.size) && !crit.getD v false && !st.clashed.getD v false

theorem isActive_iff {st : State} {crit : Array Bool} {v : Nat} :
    isActive st crit v = true ↔ ActiveNode st crit v := by
  unfold isActive ActiveNode
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]

abbrev mapPush {α β : Type} [BEq α] [Hashable α] (m : Std.HashMap α (Array β)) (k : α) (v : β) :
    Std.HashMap α (Array β) :=
  m.alter k fun o => some ((o.getD #[]).push v)

/-! #### 8.2 Certified `CoreProblem` checker -/

/-- Executable O(|problem|) verifier for `CoreProblem c`. -/
def certifyCoreProblem (c : CoreTBox p) : Bool :=
  let t := c.table
  let canonConcepts := allRange t.concepts.size fun j =>
    if h : j < t.concepts.size then t.lookup (t.concepts[j]'h) == some j else true
  let canonRoles := allRange t.roles.size fun r =>
    if h : r < t.roles.size then t.lookupRole (t.roles[r]'h) == some r else true
  let noKeys := p.keys.isEmpty
  let chainsGe2 := p.chains.all fun ch => decide (ch.body.length ≥ 2)
  let chainsInterned := p.chains.all fun ch =>
    (t.lookupRole (ch.head, false)).isSome && (ch.body.mapM (fun r => t.lookupRole r)).isSome
  let rolesCore := allRange t.roles.size fun r => isCoreObjPropIRI (c.role r).1
  let rulesCore := p.rules.all fun rs => isCoreObjPropIRI rs.1.1 && isCoreObjPropIRI rs.2.1
  let chainsCore := p.chains.all fun ch =>
    isCoreObjPropIRI ch.head && ch.body.all fun r => isCoreObjPropIRI r.1
  let charsCore :=
    p.chars.reflexive.all (fun r => isCoreObjPropIRI r && (t.lookupRole (r, false)).isSome) &&
    p.chars.irreflexive.all (fun r => isCoreObjPropIRI r && (t.lookupRole (r, false)).isSome) &&
    p.chars.asymmetric.all (fun r => isCoreObjPropIRI r && (t.lookupRole (r, false)).isSome) &&
    p.chars.disjoint.all (fun rs =>
      isCoreObjPropIRI rs.1.1 && isCoreObjPropIRI rs.2.1 &&
      (t.lookupRole rs.1).isSome && (t.lookupRole rs.2).isSome)
  let dataCore :=
    p.subData.all (fun rs => isCoreDataPropIRI rs.1 && isCoreDataPropIRI rs.2) &&
    p.disjointData.all (fun rs => isCoreDataPropIRI rs.1 && isCoreDataPropIRI rs.2) &&
    p.funcData.all isCoreDataPropIRI &&
    p.dataRanges.all (fun rd => isCoreDataPropIRI rd.1 && rd.2.isSROIQD)
  let conceptsCore := allRange t.concepts.size fun j =>
    match c.concept j with
    | .lit a _ => isCoreClassIRI a
    | .self r _ => isCoreObjPropIRI r.1 && (t.lookupRole r).isSome
    | .dataSome dp _ | .dataAll dp _ | .dataMin _ dp _ | .dataMax _ dp _ => isCoreDataPropIRI dp
    | .dataValue dp _ _ => isCoreDataPropIRI dp
    | _ => true
  let aboxCore :=
    p.objAssertions.all (fun rab => isCoreObjPropIRI rab.1) &&
    p.negObjAssertions.all (fun rab => isCoreObjPropIRI rab.1 && (t.lookupRole (rab.1, false)).isSome) &&
    p.dataAssertions.all (fun ral => isCoreDataPropIRI ral.1) &&
    p.negDataAssertions.all (fun ral => isCoreDataPropIRI ral.1)
  canonConcepts && canonRoles && noKeys && chainsGe2 && chainsInterned &&
  rolesCore && rulesCore && chainsCore && charsCore && dataCore &&
  conceptsCore && aboxCore

theorem certifyCoreProblem_sound (c : CoreTBox p) (h : certifyCoreProblem c = true) :
    CoreProblem c := by
  unfold certifyCoreProblem at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcC, hcR⟩, hnk⟩, hcg⟩, hci⟩, hrc⟩, hrul⟩, hchc⟩,
    ⟨⟨⟨hcr1, hcr2⟩, hcr3⟩, hcr4⟩⟩, ⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩⟩, hconc⟩,
    ⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩⟩
  refine {
    canon := {
      lookupComplete := fun j hj => by
        have h1 := allRange_sound hcC j hj
        simp only [hj, ↓reduceDIte, beq_iff_eq] at h1
        exact h1
      lookupRoleComplete := fun r hr => by
        have h1 := allRange_sound hcR r hr
        simp only [hr, ↓reduceDIte, beq_iff_eq] at h1
        exact h1
    }
    noKeys := List.isEmpty_iff.mp hnk
    chainsGe2 := fun ch hch => decide_eq_true_eq.mp (List.all_eq_true.mp hcg ch hch)
    chainsInterned := fun ch hch => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hci ch hch)
    rolesCore := fun r hr => allRange_sound hrc r hr
    rulesCore := fun rs hrs => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrul rs hrs)
    chainsCore := fun ch hch => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hchc ch hch)
      exact ⟨h1, fun r hr => List.all_eq_true.mp h2 r hr⟩
    charsCore := ⟨
      fun r hr => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcr1 r hr),
      fun r hr => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcr2 r hr),
      fun r hr => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcr3 r hr),
      fun rs hrs => by
        have h1 := List.all_eq_true.mp hcr4 rs hrs
        simp only [Bool.and_eq_true] at h1
        exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩⟩
    dataCore := ⟨
      fun rs hrs => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd1 rs hrs),
      fun rs hrs => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd2 rs hrs),
      fun r hr => List.all_eq_true.mp hd3 r hr,
      fun rd hrd => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd4 rd hrd)⟩
    conceptsCore := fun j hj => by
      have h1 := allRange_sound hconc j hj
      cases hcj : c.concept j with
      | lit a pos => rw [hcj] at h1; exact h1
      | self r pos => rw [hcj] at h1; exact Bool.and_eq_true_iff.mp h1
      | dataSome dp dr => rw [hcj] at h1; exact h1
      | dataAll dp dr => rw [hcj] at h1; exact h1
      | dataValue dp l pos => rw [hcj] at h1; exact h1
      | dataMin n dp dr => rw [hcj] at h1; exact h1
      | dataMax n dp dr => rw [hcj] at h1; exact h1
      | top | bottom | nom _ _ | conj _ _ | disj _ _ | some _ _ | all _ _ | min _ _ _ | max _ _ _ => trivial
    aboxCore := ⟨
      fun rab hrab => List.all_eq_true.mp ha1 rab hrab,
      fun rab hrab => Bool.and_eq_true_iff.mp (List.all_eq_true.mp ha2 rab hrab),
      fun ral hral => List.all_eq_true.mp ha3 ral hral,
      fun ral hral => List.all_eq_true.mp ha4 ral hral⟩
  }

/-! #### 8.3 Certified `SatClosed` checker (O(|active graph|)) -/

/-- Collect `PosSubterm`-reachable concept ids starting from `c.tbox` antecedents. -/
private def collectPosSubterms (t : Table) : Nat → List Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, k :: rest, seen =>
    if seen.contains k then collectPosSubterms t fuel rest seen
    else
      let seen' := seen.insert k
      match t.nodes.getD k .top with
      | .conj l r | .disj l r => collectPosSubterms t fuel (l :: r :: rest) seen'
      | .some _ f | .min 1 _ f => collectPosSubterms t fuel (f :: rest) seen'
      | _ => collectPosSubterms t fuel rest seen'

def posSubtermSet (c : CoreTBox p) : Std.HashSet Nat :=
  let roots := c.tbox.toList.map Prod.fst
  collectPosSubterms c.table (roots.length + 2 * c.table.nodes.size + 1) roots {}

def checkPosSetClosed (c : CoreTBox p) (posSet : Std.HashSet Nat) : Bool :=
  c.tbox.all (fun e => posSet.contains e.1) &&
  parAllHashSet posSet fun k =>
    match c.table.nodes.getD k .top with
    | .conj l r | .disj l r => posSet.contains l && posSet.contains r
    | .some _ f | .min 1 _ f => posSet.contains f
    | _ => true

private theorem posSet_closed_sound (c : CoreTBox p) {posSet : Std.HashSet Nat}
    (h : checkPosSetClosed c posSet = true)
    {a k : Nat} (ha : a ∈ posSet) (hsub : PosSubterm c.table a k) : k ∈ posSet := by
  obtain ⟨_, hstep⟩ := Bool.and_eq_true_iff.mp h
  have hall := parAllHashSet_sound hstep
  induction hsub with
  | refl => exact ha
  | @conjL a l r k hnd _ ih =>
    have h1 := hall a ha; rw [hnd] at h1
    exact ih (Std.HashSet.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h1).1)
  | @conjR a l r k hnd _ ih =>
    have h1 := hall a ha; rw [hnd] at h1
    exact ih (Std.HashSet.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h1).2)
  | @disjL a l r k hnd _ ih =>
    have h1 := hall a ha; rw [hnd] at h1
    exact ih (Std.HashSet.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h1).1)
  | @disjR a l r k hnd _ ih =>
    have h1 := hall a ha; rw [hnd] at h1
    exact ih (Std.HashSet.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h1).2)
  | @someF a r f k hnd _ ih =>
    have h1 := hall a ha; rw [hnd] at h1
    exact ih (Std.HashSet.contains_iff_mem.mp h1)
  | @min1F a r f k hnd _ ih =>
    have h1 := hall a ha; rw [hnd] at h1
    exact ih (Std.HashSet.contains_iff_mem.mp h1)

theorem mem_posSet_of_tbox_posSubterm (c : CoreTBox p) {posSet : Std.HashSet Nat}
    (h : checkPosSetClosed c posSet = true)
    {k : Nat} (hk : ∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) : k ∈ posSet := by
  obtain ⟨e, he, hsub⟩ := hk
  have he1 : e.1 ∈ posSet :=
    Std.HashSet.contains_iff_mem.mp (array_all_sound (Bool.and_eq_true_iff.mp h).1 e he)
  exact posSet_closed_sound c h he1 hsub

/-- Check that `affSet` contains all roles affected by `p.chains`. -/
def checkAffSetClosed (c : CoreTBox p) (ix : CoreTBox.Index) (affSet : Std.HashSet Nat) : Bool :=
  p.chains.all fun ch =>
    match c.table.lookupRole (ch.head, false) with
    | none => false
    | some h =>
      (ix.superRoles.getD h #[]).all affSet.contains &&
      (ix.superRoles.getD (ix.inverse.getD h h) #[]).all affSet.contains

theorem mem_affSet_of_affected (c : CoreTBox p) (hcore : CoreProblem c)
    {affSet : Std.HashSet Nat} (haff : checkAffSetClosed c c.index affSet = true)
    {ρ : Nat} (hρlt : ρ < c.table.roles.size) (ha : AffectedRole p (c.role ρ)) :
    ρ ∈ affSet := by
  obtain ⟨ch, hch, hsub | hsub⟩ := ha
  · have hchOk := List.all_eq_true.mp haff ch hch
    cases hlk : c.table.lookupRole (ch.head, false) with
    | none => rw [hlk] at hchOk; simp at hchOk
    | some h =>
      rw [hlk] at hchOk
      obtain ⟨hfwd, _⟩ := Bool.and_eq_true_iff.mp hchOk
      have hspec := Table.lookupRole_spec hlk
      have hlt : h < c.table.roles.size := Table.lt_of_getElem? hspec
      have heq : c.role h = (ch.head, false) := c.role_eq_of_getElem? hspec
      have hsup := superRoles_of_roleSubStar c hcore.canon hlt hρlt (heq.symm ▸ hsub)
      exact Std.HashSet.contains_iff_mem.mp (array_all_sound hfwd ρ hsup)
  · have hchOk := List.all_eq_true.mp haff ch hch
    cases hlk : c.table.lookupRole (ch.head, false) with
    | none => rw [hlk] at hchOk; simp at hchOk
    | some h =>
      rw [hlk] at hchOk
      obtain ⟨_, hrev⟩ := Bool.and_eq_true_iff.mp hchOk
      have hspec := Table.lookupRole_spec hlk
      have hlt : h < c.table.roles.size := Table.lt_of_getElem? hspec
      have heq : c.role h = (ch.head, false) := c.role_eq_of_getElem? hspec
      have hinv := c.index_inverse_sound hlt
      have hinvEq : c.role (c.index.inverse.getD h h) = (ch.head, true) := by
        have h2 := hinv.2
        change c.role (c.index.inverse.getD h h) = flipRole (c.role h) at h2
        rw [h2, heq]; rfl
      have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρlt (hinvEq.symm ▸ hsub)
      exact Std.HashSet.contains_iff_mem.mp (array_all_sound hrev ρ hsup)

theorem not_affected_of_not_mem_affSet (c : CoreTBox p) (hcore : CoreProblem c)
    {affSet : Std.HashSet Nat} (haff : checkAffSetClosed c c.index affSet = true)
    {ρ : Nat} (hρlt : ρ < c.table.roles.size) (hnot : affSet.contains ρ = false) :
    ¬ AffectedRole p (c.role ρ) := by
  intro ha
  have hmem := mem_affSet_of_affected c hcore haff hρlt ha
  rw [Std.HashSet.contains_iff_mem.mpr hmem] at hnot
  cases hnot

/-- Check `NonComposedChains p`. -/
def checkNonComposedChains (c : CoreTBox p) (ix : CoreTBox.Index) (affSet : Std.HashSet Nat) : Bool :=
  p.chains.all fun ch =>
    match c.table.lookupRole (ch.head, false) with
    | none => false
    | some h =>
      if ch.body == [(ch.head, false), (ch.head, false)] then
        p.chains.all fun ch' =>
          ch' == ch || match c.table.lookupRole (ch'.head, false) with
          | none => false
          | some h' =>
            !(ix.superRoles.getD h' #[]).contains h &&
            !(ix.superRoles.getD (ix.inverse.getD h' h') #[]).contains h
      else
        ch.body.all fun b => match c.table.lookupRole b with
          | some br => !affSet.contains br
          | none => false

theorem checkNonComposedChains_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {affSet : Std.HashSet Nat} (haff : checkAffSetClosed c c.index affSet = true)
    (h : checkNonComposedChains c c.index affSet = true) : NonComposedChains p := by
  intro ch hch
  have h1 := List.all_eq_true.mp h ch hch
  cases hlk : c.table.lookupRole (ch.head, false) with
  | none => rw [hlk] at h1; simp at h1
  | some hid =>
    rw [hlk] at h1; dsimp only at h1
    have hspec := Table.lookupRole_spec hlk
    have hlt : hid < c.table.roles.size := Table.lt_of_getElem? hspec
    have heq : c.role hid = (ch.head, false) := c.role_eq_of_getElem? hspec
    by_cases htr : (ch.body == [(ch.head, false), (ch.head, false)]) = true
    · rw [ite_eq_left htr] at h1
      refine .inl ⟨beq_iff_eq.mp htr, fun ch' hch' hne => ?_⟩
      have h2 := List.all_eq_true.mp h1 ch' hch'
      have hneB : (ch' == ch) = false := beq_false_of_ne hne
      rw [hneB, Bool.false_or] at h2
      cases hlk' : c.table.lookupRole (ch'.head, false) with
      | none => rw [hlk'] at h2; simp at h2
      | some hid' =>
        rw [hlk'] at h2; dsimp only at h2
        obtain ⟨hn1, hn2⟩ := Bool.and_eq_true_iff.mp h2
        have hspec' := Table.lookupRole_spec hlk'
        have hlt' : hid' < c.table.roles.size := Table.lt_of_getElem? hspec'
        have heq' : c.role hid' = (ch'.head, false) := c.role_eq_of_getElem? hspec'
        have hinv' := c.index_inverse_sound hlt'
        have hinvEq' : c.role (c.index.inverse.getD hid' hid') = (ch'.head, true) := by
          have h2' := hinv'.2
          change c.role (c.index.inverse.getD hid' hid') = flipRole (c.role hid') at h2'
          rw [h2', heq']; rfl
        constructor
        · intro hsub
          have hsup := superRoles_of_roleSubStar c hcore.canon hlt' hlt (by rw [heq', heq]; exact hsub)
          have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
          rw [hc] at hn1; cases hn1
        · intro hsub
          have hsup := superRoles_of_roleSubStar c hcore.canon hinv'.1 hlt (by rw [hinvEq', heq]; exact hsub)
          have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
          rw [hc] at hn2; cases hn2
    · rw [ite_eq_right htr] at h1
      refine .inr fun b hb => ?_
      have h2 := List.all_eq_true.mp h1 b hb
      cases hlkb : c.table.lookupRole b with
      | none => rw [hlkb] at h2; simp at h2
      | some br =>
        rw [hlkb] at h2; dsimp only at h2
        have hspecb := Table.lookupRole_spec hlkb
        have hltb : br < c.table.roles.size := Table.lt_of_getElem? hspecb
        have heqb : c.role br = b := c.role_eq_of_getElem? hspecb
        rw [← heqb]
        exact not_affected_of_not_mem_affSet c hcore haff hltb (by simpa using h2)

/-- Sub-checker 1: sizes, `nodeOfWf`, `labelInBounds`, `repInLabels`, `topInLabels`, `labelListIff`. -/
def certSizesAndNodes (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  let n := st.rep.size
  let sizesOk :=
    st.labels.size == n && st.labelList.size == n && st.out.size == n &&
    st.inn.size == n && st.loops.size == n && st.clashed.size == n && crit.size == n
  let nodeOfOk := allHashMap st.nodeOf fun k v =>
    decide (v < n) && st.rep.getD v 0 == k
  let topOpt := c.table.lookup .top
  let nodesOk := parAllRangeC n fun v =>
    if !isActive st crit v then true
    else
      let lab := st.labels.getD v {}
      let ll := st.labelList.getD v #[]
      let llSet : Std.HashSet Nat := ll.foldl (fun s j => s.insert j) {}
      let llSub := ll.all fun j => lab.contains j && decide (j < c.table.concepts.size)
      let labSub := allHashSet lab llSet.contains
      let repOk := lab.contains (st.rep.getD v 0)
      let topOk := match topOpt with | some j => lab.contains j | none => true
      llSub && labSub && repOk && topOk
  sizesOk && nodeOfOk && nodesOk

theorem certSizesAndNodes_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    (h : certSizesAndNodes c st crit = true) :
    st.labels.size = st.rep.size ∧ st.labelList.size = st.rep.size ∧
    st.out.size = st.rep.size ∧ st.inn.size = st.rep.size ∧
    st.loops.size = st.rep.size ∧ st.clashed.size = st.rep.size ∧ crit.size = st.rep.size ∧
    (∀ k v, st.nodeOf[k]? = some v → v < st.rep.size ∧ st.rep.getD v 0 = k) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size) ∧
    (∀ v, ActiveNode st crit v → st.rep.getD v 0 ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j, c.table.lookup .top = some j → j ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {}) := by
  unfold certSizesAndNodes at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hno⟩, hnodes⟩
  have hllIff : ∀ v, ActiveNode st crit v →
      (∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {}) ∧
      (∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size) ∧
      (st.rep.getD v 0 ∈ st.labels.getD v {}) ∧
      (∀ j, c.table.lookup .top = some j → j ∈ st.labels.getD v {}) := by
    intro v hv
    have hvn := parAllRangeC_sound hnodes v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hvn
    rcases hvn with ⟨⟨⟨hllSub, hlabSub⟩, hrep⟩, htop⟩
    have hiff : ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {} := fun j =>
      ⟨fun hj => Std.HashSet.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (array_all_sound hllSub j hj)).1,
       fun hj => hashSet_ofArray_mem _ (Std.HashSet.contains_iff_mem.mp (allHashSet_sound hlabSub j hj))⟩
    refine ⟨hiff, fun j hj => ?_, Std.HashSet.contains_iff_mem.mp hrep, fun j hlk => ?_⟩
    · exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (array_all_sound hllSub j ((hiff j).mpr hj))).2
    · rw [hlk] at htop; exact Std.HashSet.contains_iff_mem.mp htop
  exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3, beq_iff_eq.mp h4,
    beq_iff_eq.mp h5, beq_iff_eq.mp h6, beq_iff_eq.mp h7,
    fun k v hget => by
      obtain ⟨hlt, heq⟩ := Bool.and_eq_true_iff.mp (allHashMap_sound hno k v hget)
      exact ⟨decide_eq_true_eq.mp hlt, beq_iff_eq.mp heq⟩,
    fun v hv => (hllIff v hv).2.1,
    fun v hv => (hllIff v hv).2.2.1,
    fun v hv => (hllIff v hv).2.2.2,
    fun v hv => (hllIff v hv).1⟩

/-- Helper: check `groupTargetEq` in O(|edges|) using a group → target map. -/
private def checkGroupTargets (edges : Array WitnessEdge) : Bool :=
  let gmap : Std.HashMap Nat Nat := edges.foldl (init := {}) fun m e => m.insert e.group e.target
  edges.all fun e => gmap[e.group]? == some e.target

private theorem checkGroupTargets_sound {edges : Array WitnessEdge}
    (h : checkGroupTargets edges = true) :
    ∀ e₁ ∈ edges.toList, ∀ e₂ ∈ edges.toList, e₁.group = e₂.group → e₁.target = e₂.target := by
  intro e₁ he₁ e₂ he₂ hgrp
  unfold checkGroupTargets at h
  have h1 := beq_iff_eq.mp (array_all_sound h e₁ he₁)
  have h2 := beq_iff_eq.mp (array_all_sound h e₂ he₂)
  rw [hgrp] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-! #### Hashed membership indices for the sub-checkers -/

/-- All `(key, value)` pairs of a map of arrays, as a hash set (for fast membership checks). -/
def mapArrSet {β : Type} [BEq β] [Hashable β] (m : Std.HashMap Nat (Array β)) :
    Std.HashSet (Nat × β) :=
  m.fold (fun s a arr => arr.foldl (fun s b => s.insert (a, b)) s) {}

private theorem mapArrSet_inner {β : Type} [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (a : Nat) (bs : List β) (s : Std.HashSet (Nat × β)) (x : Nat × β)
    (h : (bs.foldl (fun s b => s.insert (a, b)) s).contains x = true) :
    s.contains x = true ∨ (x.1 = a ∧ x.2 ∈ bs) := by
  induction bs generalizing s with
  | nil => exact .inl h
  | cons b bs ih =>
    rcases ih _ h with h' | h'
    · rw [Std.HashSet.contains_insert] at h'
      rcases Bool.or_eq_true_iff.mp h' with he | hs
      · have := eq_of_beq he; subst this; exact .inr ⟨rfl, List.mem_cons_self⟩
      · exact .inl hs
    · exact .inr ⟨h'.1, List.mem_cons_of_mem _ h'.2⟩

private theorem mapArrSet_outer {β : Type} [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (L : List (Nat × Array β)) (s : Std.HashSet (Nat × β)) (x : Nat × β)
    (h : (L.foldl (fun s p => p.2.foldl (fun s b => s.insert (p.1, b)) s) s).contains x = true) :
    s.contains x = true ∨ ∃ p ∈ L, x.1 = p.1 ∧ x.2 ∈ p.2.toList := by
  induction L generalizing s with
  | nil => exact .inl h
  | cons p L ih =>
    rcases ih _ h with h' | h'
    · simp only [] at h'; rw [← Array.foldl_toList] at h'
      rcases mapArrSet_inner p.1 p.2.toList s x h' with h'' | h''
      · exact .inl h''
      · exact .inr ⟨p, List.mem_cons_self, h''⟩
    · obtain ⟨q, hq, h1, h2⟩ := h'
      exact .inr ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩

theorem mapArrSet_sound {β : Type} [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    {m : Std.HashMap Nat (Array β)} {a : Nat} {b : β}
    (h : (mapArrSet m).contains (a, b) = true) : b ∈ (m.getD a #[]).toList := by
  unfold mapArrSet at h
  rw [Std.HashMap.fold_eq_foldl_toList] at h
  rcases mapArrSet_outer m.toList {} (a, b) h with h' | ⟨p, hp, h1, h2⟩
  · simp at h'
  · have hp' : (p.1, p.2) ∈ m.toList := hp
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at hp'
    simp only at h1; subst h1
    rw [Std.HashMap.getD_eq_getD_getElem?, hp']
    exact h2

/-- `(i, b)` pairs of the inner arrays of `A` larger than `thr`, as a hash set. -/
def arrArrSet {β : Type} [BEq β] [Hashable β] (A : Array (Array β)) (thr : Nat) :
    Std.HashSet (Nat × β) :=
  (List.range A.size).foldl (fun s i =>
    let a := A.getD i #[]
    if thr < a.size then a.foldl (fun s b => s.insert (i, b)) s else s) {}

/-- Membership of `x` in `A[i]`: linear for small arrays, hashed for large ones. -/
def arrHas {β : Type} [BEq β] [Hashable β] (big : Std.HashSet (Nat × β)) (A : Array (Array β))
    (i : Nat) (x : β) : Bool :=
  let a := A.getD i #[]
  if a.size ≤ 16 then a.contains x else big.contains (i, x)

private theorem arrArrSet_outer {β : Type} [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (A : Array (Array β)) (thr : Nat) (L : List Nat) (s : Std.HashSet (Nat × β)) (x : Nat × β)
    (h : (L.foldl (fun s i =>
      let a := A.getD i #[]
      if thr < a.size then a.foldl (fun s b => s.insert (i, b)) s else s) s).contains x = true) :
    s.contains x = true ∨ x.2 ∈ (A.getD x.1 #[]).toList := by
  induction L generalizing s with
  | nil => exact .inl h
  | cons i L ih =>
    rcases ih _ h with h' | h'
    · simp only [] at h'
      split at h'
      · rw [← Array.foldl_toList] at h'
        rcases mapArrSet_inner i (A.getD i #[]).toList s x h' with h'' | ⟨h1, h2⟩
        · exact .inl h''
        · exact .inr (h1 ▸ h2)
      · exact .inl h'
    · exact .inr h'

theorem arrHas_sound {β : Type} [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    {A : Array (Array β)} {thr i : Nat} {x : β}
    (h : arrHas (arrArrSet A thr) A i x = true) : x ∈ (A.getD i #[]).toList := by
  unfold arrHas at h
  simp only [] at h
  split at h
  · exact Array.mem_def.mp (Array.contains_iff_mem.mp h)
  · unfold arrArrSet at h
    rcases arrArrSet_outer A thr _ {} (i, x) h with h' | h'
    · simp at h'
    · exact h'

/-- Sub-checker 2: `outWf`, `groupTargetEq`, `activeOut`. -/
def certEdges (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  let innSet := arrArrSet st.inn 16
  parAllRangeC st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let edges := st.out.getD v #[]
      checkGroupTargets edges &&
      edges.all fun e =>
        isActive st crit e.target &&
        decide (e.role < c.table.roles.size) &&
        decide (e.count ≥ 1) &&
        arrHas innSet st.inn e.target (e.role, v) &&
        (st.labels.getD e.target {}).contains e.filler

theorem certEdges_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    (h : certEdges c st crit = true) :
    (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
      e.target < st.rep.size ∧ e.role < c.table.roles.size ∧ e.count ≥ 1 ∧
      (e.role, v) ∈ (st.inn.getD e.target #[]).toList ∧ e.filler ∈ st.labels.getD e.target {}) ∧
    (∀ v, ActiveNode st crit v →
      ∀ e₁ ∈ (st.out.getD v #[]).toList, ∀ e₂ ∈ (st.out.getD v #[]).toList,
        e₁.group = e₂.group → e₁.target = e₂.target) ∧
    (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target) := by
  have hvOk : ∀ v, ActiveNode st crit v →
      checkGroupTargets (st.out.getD v #[]) = true ∧
      ∀ e ∈ (st.out.getD v #[]).toList,
        ActiveNode st crit e.target ∧ e.role < c.table.roles.size ∧ e.count ≥ 1 ∧
        (e.role, v) ∈ (st.inn.getD e.target #[]).toList ∧ e.filler ∈ st.labels.getD e.target {} := by
    intro v hv
    have h1 := parAllRangeC_sound h v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    refine ⟨h1.1, fun e he => ?_⟩
    have h2 := array_all_sound h1.2 e he
    simp only [Bool.and_eq_true] at h2
    exact ⟨isActive_iff.mp h2.1.1.1.1, decide_eq_true_eq.mp h2.1.1.1.2,
      decide_eq_true_eq.mp h2.1.1.2, arrHas_sound h2.1.2,
      Std.HashSet.contains_iff_mem.mp h2.2⟩
  exact ⟨fun v hv e he => by
      obtain ⟨ha, hr, hc, hi, hf⟩ := (hvOk v hv).2 e he
      exact ⟨ha.1, hr, hc, hi, hf⟩,
    fun v hv => checkGroupTargets_sound (hvOk v hv).1,
    fun v hv e he => ((hvOk v hv).2 e he).1⟩

/-- Helper: active node has a positive nominal (O(|labelList[v]|) given `labelListIff`). -/
def hasPosNomArr (c : CoreTBox p) (st : State) (v : Nat) : Bool :=
  (st.labelList.getD v #[]).any fun j =>
    decide (j < c.table.concepts.size) &&
    match c.concept j with
    | .nom _ true => true
    | _ => false

theorem hasPosNomArr_iff (c : CoreTBox p) {st : State} {v : Nat}
    (hll : ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {}) :
    hasPosNomArr c st v = true ↔ hasPosNom c st v := by
  unfold hasPosNomArr hasPosNom
  constructor
  · intro h
    obtain ⟨i, hi, hcond⟩ := Array.any_eq_true.mp h
    obtain ⟨hlt, hnom⟩ := Bool.and_eq_true_iff.mp hcond
    have hjMem : (st.labelList.getD v #[])[i] ∈ (st.labelList.getD v #[]).toList :=
      array_mem_toList_iff.mpr ⟨i, hi, rfl⟩
    refine ⟨_, (hll _).mp hjMem, decide_eq_true_eq.mp hlt, ?_⟩
    cases hcj : c.concept (st.labelList.getD v #[])[i] with
    | nom a pos =>
      cases pos with
      | true => exact ⟨a, rfl⟩
      | false => rw [hcj] at hnom; dsimp only at hnom; cases hnom
    | _ => rw [hcj] at hnom; dsimp only at hnom; cases hnom
  · rintro ⟨j, hj, hjlt, a, hcj⟩
    have hjLL : j ∈ (st.labelList.getD v #[]).toList := (hll j).mpr hj
    obtain ⟨i, hi, rfl⟩ := array_mem_toList_iff.mp hjLL
    apply Array.any_eq_true.mpr
    refine ⟨i, hi, ?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hjlt, by rw [hcj]⟩

/-- Sub-checker 3: loops and role characteristics. -/
def certLoopsAndChars (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) : Bool :=
  let t := c.table
  let hasNonSimple : Bool :=
    p.chars.irreflexive.any (fun r => (t.lookupRole (r, false)).any affSet.contains) ||
    p.chars.asymmetric.any (fun r => (t.lookupRole (r, false)).any affSet.contains) ||
    p.chars.disjoint.any (fun rs =>
      (t.lookupRole rs.1).any affSet.contains || (t.lookupRole rs.2).any affSet.contains) ||
    selfCharAffected c affSet.contains
  let selfRoleIds : Array Nat := Id.run do
    let mut out : Array Nat := #[]
    for k in [0:t.concepts.size] do
      if let .self r _ := c.concept k then
        if let some ρ := t.lookupRole r then out := out.push ρ
    return out
  let selfIdsComplete : Bool := allRange t.concepts.size fun k =>
    match c.concept k with
    | .self r _ => match t.lookupRole r with | some ρ => selfRoleIds.contains ρ | none => true
    | _ => true
  let hasCharPair : Bool := !p.chars.asymmetric.isEmpty || !p.chars.disjoint.isEmpty
  let nomEdgesByPair : Std.HashMap (Nat × Nat) (Array Nat) :=
    if !hasCharPair then {}
    else Id.run do
      let mut m : Std.HashMap (Nat × Nat) (Array Nat) := {}
      for v in [0:st.rep.size] do
        if !isActive st crit v || !hasPosNomArr c st v then continue
        let cv := canonNom c st crit v
        for e in st.out.getD v #[] do
          if hasPosNomArr c st e.target then
            let cw := canonNom c st crit e.target
            m := m.alter (cv, cw) fun old => some ((old.getD #[]).push e.role)
      return m
  let nomPairComplete : Bool :=
    if !hasCharPair then true
    else allRange st.rep.size fun v =>
      if !isActive st crit v || !hasPosNomArr c st v then true
      else
        let cv := canonNom c st crit v
        (st.out.getD v #[]).all fun e =>
          if !hasPosNomArr c st e.target then true
          else
            let cw := canonNom c st crit e.target
            (nomEdgesByPair.getD (cv, cw) #[]).contains e.role
  selfIdsComplete && nomPairComplete &&
  parAllRangeC st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let loops := st.loops.getD v {}
      let edges := st.out.getD v #[]
      let vHasNom := hasPosNomArr c st v
      let loopsOk :=
        allHashSet loops (fun ρ =>
          decide (ρ < t.roles.size) &&
          (ix.superRoles.getD ρ #[]).all loops.contains &&
          loops.contains (ix.inverse.getD ρ ρ)) &&
        p.chars.reflexive.all (fun r => match t.lookupRole (r, false) with | some ρ => loops.contains ρ | none => true) &&
        p.chars.irreflexive.all (fun r => match t.lookupRole (r, false) with | some ρ => !loops.contains ρ | none => true) &&
        p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with | some ρ => !loops.contains ρ | none => true) &&
        p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
          | some a, some b => !(loops.contains a && loops.contains b)
          | _, _ => true)
      let edgesCharOk := edges.all fun e =>
        let sup := ix.superRoles.getD e.role #[]
        let asymOk := p.chars.asymmetric.all fun r =>
          match t.lookupRole (r, false) with
          | some ρ => !(sup.contains ρ && sup.contains (ix.inverse.getD ρ ρ))
          | none => true
        let disjOk := p.chars.disjoint.all fun rs =>
          match t.lookupRole rs.1, t.lookupRole rs.2 with
          | some a, some b =>
            !(sup.contains a && sup.contains b) &&
            !(sup.contains (ix.inverse.getD a a) && sup.contains (ix.inverse.getD b b))
          | _, _ => true
        let nomSelfOk :=
          if !vHasNom || !hasPosNomArr c st e.target ||
             canonNom c st crit v != canonNom c st crit e.target then true
          else
            p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
              | some ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ)
              | none => true) &&
            p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
              | some a, some b =>
                !sup.contains a && !sup.contains b &&
                !sup.contains (ix.inverse.getD a a) && !sup.contains (ix.inverse.getD b b)
              | _, _ => true) &&
            p.chars.irreflexive.all (fun r => match t.lookupRole (r, false) with
              | some ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ)
              | none => true) &&
            selfRoleIds.all (fun ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ))
        let nomPairOk :=
          if !hasCharPair || !hasPosNomArr c st e.target then true
          else
            let ce := canonNom c st crit e.target
            let sameSrcOk := edges.all fun e₂ =>
              if !hasPosNomArr c st e₂.target || canonNom c st crit e₂.target != ce then true
              else
                let s2 := ix.superRoles.getD e₂.role #[]
                p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
                  | some ρ => !(sup.contains ρ && s2.contains (ix.inverse.getD ρ ρ))
                  | none => true) &&
                p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
                  | some a, some b =>
                    !(sup.contains a && s2.contains b) &&
                    !(sup.contains (ix.inverse.getD a a) && s2.contains (ix.inverse.getD b b))
                  | _, _ => true)
            let innBackOk := (st.inn.getD v #[]).all fun (rIn, u) =>
              if !isActive st crit u || !hasPosNomArr c st u || canonNom c st crit u != ce then true
              else
                let sIn := ix.superRoles.getD rIn #[]
                p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
                  | some ρ =>
                    !(sIn.contains ρ && sup.contains ρ) &&
                    !(sIn.contains (ix.inverse.getD ρ ρ) && sup.contains (ix.inverse.getD ρ ρ))
                  | none => true) &&
                p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
                  | some a, some b =>
                    !(sIn.contains a && sup.contains (ix.inverse.getD b b)) &&
                    !(sIn.contains (ix.inverse.getD a a) && sup.contains b) &&
                    !(sIn.contains b && sup.contains (ix.inverse.getD a a)) &&
                    !(sIn.contains (ix.inverse.getD b b) && sup.contains a)
                  | _, _ => true)
            let oppNomOk :=
              if !vHasNom then true
              else
                let cv := canonNom c st crit v
                (nomEdgesByPair.getD (ce, cv) #[]).all fun r₂ =>
                  let s2 := ix.superRoles.getD r₂ #[]
                  p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
                    | some ρ =>
                      !(sup.contains ρ && s2.contains ρ) &&
                      !(sup.contains (ix.inverse.getD ρ ρ) && s2.contains (ix.inverse.getD ρ ρ))
                    | none => true) &&
                  p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
                    | some a, some b =>
                      !(sup.contains a && s2.contains (ix.inverse.getD b b)) &&
                      !(sup.contains (ix.inverse.getD a a) && s2.contains b)
                    | _, _ => true)
            sameSrcOk && innBackOk && oppNomOk
        asymOk && disjOk && nomSelfOk && nomPairOk
      let groupCharOk :=
        if !hasCharPair then true
        else
          let byGrp : Std.HashMap Nat (Array Nat) := Id.run do
            let mut m : Std.HashMap Nat (Array Nat) := {}
            for idx in [0:edges.size] do
              m := mapPush m edges[idx]!.group idx
            return m
          let byGrpOk := allRange edges.size fun idx =>
            if h : idx < edges.size then (byGrp.getD edges[idx].group #[]).contains idx else true
          byGrpOk && allHashMap byGrp fun _ grp =>
            grp.all fun i₁ => grp.all fun i₂ =>
              if i₁ == i₂ then true
              else
                match edges[i₁]?, edges[i₂]? with
                | some e₁, some e₂ =>
                  let s1 := ix.superRoles.getD e₁.role #[]
                  let s2 := ix.superRoles.getD e₂.role #[]
                  p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
                    | some ρ => !(s1.contains ρ && s2.contains (ix.inverse.getD ρ ρ))
                    | none => true) &&
                  p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
                    | some a, some b =>
                      !(s1.contains a && s2.contains b) &&
                      !(s1.contains (ix.inverse.getD a a) && s2.contains (ix.inverse.getD b b))
                    | _, _ => true)
                | _, _ => false
      let nonSimpleOk :=
        if !hasNonSimple then true
        else edges.isEmpty && (st.inn.getD v #[]).isEmpty && loops.isEmpty
      loopsOk && edgesCharOk && groupCharOk && nonSimpleOk

theorem certLoopsAndChars_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat}
    (haff : checkAffSetClosed c c.index affSet = true)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (houtWf : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
      e.target < st.rep.size ∧ e.role < c.table.roles.size ∧ e.count ≥ 1 ∧
      (e.role, v) ∈ (st.inn.getD e.target #[]).toList ∧ e.filler ∈ st.labels.getD e.target {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLoopsAndChars c c.index st crit affSet = true) :
    (∀ v, ActiveNode st crit v → ∀ ρ ∈ st.loops.getD v {}, ρ < c.table.roles.size) ∧
    (∀ v, ActiveNode st crit v → ∀ ρ ∈ st.loops.getD v {},
      ∀ s ∈ (c.index.superRoles.getD ρ #[]).toList, s ∈ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ ρ ∈ st.loops.getD v {},
      c.index.inverse.getD ρ ρ ∈ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ r ∈ p.chars.reflexive, ∀ ρ,
      c.table.lookupRole (r, false) = some ρ → ρ ∈ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ r ∈ p.chars.irreflexive, ∀ ρ,
      c.table.lookupRole (r, false) = some ρ → ρ ∉ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ r ∈ p.chars.asymmetric, ∀ ρ,
      c.table.lookupRole (r, false) = some ρ → ρ ∉ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ rs ∈ p.chars.disjoint, ∀ a b,
      c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
      ¬ (a ∈ st.loops.getD v {} ∧ b ∈ st.loops.getD v {})) ∧
    (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
      ∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
      ¬ (ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧
         c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e.role #[]).toList)) ∧
    (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
      ∀ rs ∈ p.chars.disjoint, ∀ a b,
      c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
      ¬ (a ∈ (c.index.superRoles.getD e.role #[]).toList ∧
         b ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
      ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e.role #[]).toList ∧
         c.index.inverse.getD b b ∈ (c.index.superRoles.getD e.role #[]).toList)) ∧
    (∀ v, ActiveNode st crit v →
      ∀ e₁ ∈ (st.out.getD v #[]).toList, ∀ e₂ ∈ (st.out.getD v #[]).toList,
        e₁.group = e₂.group → e₁ ≠ e₂ →
        (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
          ¬ (ρ ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e₂.role #[]).toList)) ∧
        (∀ rs ∈ p.chars.disjoint, ∀ a b,
          c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
          ¬ (a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             b ∈ (c.index.superRoles.getD e₂.role #[]).toList) ∧
          ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             c.index.inverse.getD b b ∈ (c.index.superRoles.getD e₂.role #[]).toList))) ∧
    ((∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
        hasPosNom c st v → hasPosNom c st e.target →
        canonNom c st crit v = canonNom c st crit e.target →
        (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
          ρ ∉ (c.index.superRoles.getD e.role #[]).toList ∧
          c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e.role #[]).toList) ∧
        (∀ rs ∈ p.chars.disjoint, ∀ a b,
          c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
          a ∉ (c.index.superRoles.getD e.role #[]).toList ∧
          b ∉ (c.index.superRoles.getD e.role #[]).toList ∧
          c.index.inverse.getD a a ∉ (c.index.superRoles.getD e.role #[]).toList ∧
          c.index.inverse.getD b b ∉ (c.index.superRoles.getD e.role #[]).toList) ∧
        (∀ r ∈ p.chars.irreflexive, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
          ρ ∉ (c.index.superRoles.getD e.role #[]).toList ∧
          c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e.role #[]).toList) ∧
        (∀ r pos, (∃ k, k < c.table.concepts.size ∧ c.concept k = .self r pos) →
          ∀ ρ, c.table.lookupRole r = some ρ →
          ρ ∉ (c.index.superRoles.getD e.role #[]).toList ∧
          c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e.role #[]).toList)) ∧
      (∀ v, ActiveNode st crit v →
        ∀ e₁ ∈ (st.out.getD v #[]).toList, ∀ e₂ ∈ (st.out.getD v #[]).toList,
        hasPosNom c st e₁.target → hasPosNom c st e₂.target →
        canonNom c st crit e₁.target = canonNom c st crit e₂.target →
        (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
          ¬ (ρ ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e₂.role #[]).toList)) ∧
        (∀ rs ∈ p.chars.disjoint, ∀ a b,
          c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
          ¬ (a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             b ∈ (c.index.superRoles.getD e₂.role #[]).toList) ∧
          ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             c.index.inverse.getD b b ∈ (c.index.superRoles.getD e₂.role #[]).toList))) ∧
      (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
        hasPosNom c st e.target →
        ∀ u, ActiveNode st crit u → hasPosNom c st u →
        canonNom c st crit u = canonNom c st crit e.target →
        ∀ e_in ∈ (st.out.getD u #[]).toList, e_in.target = v →
        (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
          ¬ (ρ ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
             ρ ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
          ¬ (c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
             c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e.role #[]).toList)) ∧
        (∀ rs ∈ p.chars.disjoint, ∀ a b,
          c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
          ¬ (a ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
             c.index.inverse.getD b b ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
          ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
             b ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
          ¬ (b ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
             c.index.inverse.getD a a ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
          ¬ (c.index.inverse.getD b b ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
             a ∈ (c.index.superRoles.getD e.role #[]).toList))) ∧
      (∀ v₁, ActiveNode st crit v₁ → hasPosNom c st v₁ →
        ∀ e₁ ∈ (st.out.getD v₁ #[]).toList, hasPosNom c st e₁.target →
        ∀ v₂, ActiveNode st crit v₂ → hasPosNom c st v₂ →
        ∀ e₂ ∈ (st.out.getD v₂ #[]).toList, hasPosNom c st e₂.target →
        canonNom c st crit v₁ = canonNom c st crit e₂.target →
        canonNom c st crit e₁.target = canonNom c st crit v₂ →
        (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
          ¬ (ρ ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             ρ ∈ (c.index.superRoles.getD e₂.role #[]).toList) ∧
          ¬ (c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e₂.role #[]).toList)) ∧
        (∀ rs ∈ p.chars.disjoint, ∀ a b,
          c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
          ¬ (a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             c.index.inverse.getD b b ∈ (c.index.superRoles.getD e₂.role #[]).toList) ∧
          ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             b ∈ (c.index.superRoles.getD e₂.role #[]).toList)))) ∧
    (∀ v, ActiveNode st crit v →
      ((∃ r ∈ p.chars.irreflexive, AffectedRole p (r, false)) ∨
       (∃ r ∈ p.chars.asymmetric, AffectedRole p (r, false)) ∨
       (∃ rs ∈ p.chars.disjoint, AffectedRole p rs.1 ∨ AffectedRole p rs.2) ∨
       (∃ r pos, (∃ k, k < c.table.concepts.size ∧ c.concept k = .self r pos ∧
       (pos = false ∨ ∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k)) ∧ AffectedRole p r)) →
      st.out.getD v #[] = #[] ∧ st.inn.getD v #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD v {}) := by
  unfold certLoopsAndChars at h
  dsimp only at h
  obtain ⟨h1, hnodes⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hselfComp, hnomPairComp⟩ := Bool.and_eq_true_iff.mp h1
  have hmemNot : ∀ {arr : Array Nat} {x : Nat}, (!arr.contains x) = true → x ∉ arr.toList := by
    intro arr x hnot hmem
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hmem)
    rw [hc] at hnot; cases hnot
  have hpairNot : ∀ {arr1 arr2 : Array Nat} {x y : Nat},
      (!(arr1.contains x && arr2.contains y)) = true → ¬ (x ∈ arr1.toList ∧ y ∈ arr2.toList) := by
    intro arr1 arr2 x y hnot ⟨hx, hy⟩
    have hc1 := Array.contains_iff_mem.mpr (Array.mem_def.mpr hx)
    have hc2 := Array.contains_iff_mem.mpr (Array.mem_def.mpr hy)
    rw [hc1, hc2] at hnot; cases hnot
  have hnsTrue : ((∃ r ∈ p.chars.irreflexive, AffectedRole p (r, false)) ∨
      (∃ r ∈ p.chars.asymmetric, AffectedRole p (r, false)) ∨
      (∃ rs ∈ p.chars.disjoint, AffectedRole p rs.1 ∨ AffectedRole p rs.2) ∨
      (∃ r pos, (∃ k, k < c.table.concepts.size ∧ c.concept k = .self r pos ∧
       (pos = false ∨ ∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k)) ∧ AffectedRole p r)) →
      (p.chars.irreflexive.any (fun r => (c.table.lookupRole (r, false)).any affSet.contains) ||
       p.chars.asymmetric.any (fun r => (c.table.lookupRole (r, false)).any affSet.contains) ||
       p.chars.disjoint.any (fun rs =>
         (c.table.lookupRole rs.1).any affSet.contains || (c.table.lookupRole rs.2).any affSet.contains) ||
       selfCharAffected c affSet.contains) = true := by
    have hlookAff : ∀ {r : Sabrina.ALC.OrientedRole} {ρ : Nat},
        c.table.lookupRole r = some ρ → AffectedRole p r → affSet.contains ρ = true := by
      intro r ρ hlk ha
      have hspec := Table.lookupRole_spec hlk
      have hlt : ρ < c.table.roles.size := Table.lt_of_getElem? hspec
      have heq : c.role ρ = r := c.role_eq_of_getElem? hspec
      exact Std.HashSet.contains_iff_mem.mpr (mem_affSet_of_affected c hcore haff hlt (heq.symm ▸ ha))
    rintro (⟨r, hr, ha⟩ | ⟨r, hr, ha⟩ | ⟨rs, hrs, ha | ha⟩ | ⟨r, pos, ⟨k, hklt, hck, hpos⟩, ha⟩)
    · obtain ⟨ρ, hlk⟩ := Option.isSome_iff_exists.mp (hcore.charsCore.2.1 r hr).2
      have h1 : p.chars.irreflexive.any (fun r => (c.table.lookupRole (r, false)).any affSet.contains) = true :=
        List.any_eq_true.mpr ⟨r, hr, by rw [hlk]; exact hlookAff hlk ha⟩
      simp [h1]
    · obtain ⟨ρ, hlk⟩ := Option.isSome_iff_exists.mp (hcore.charsCore.2.2.1 r hr).2
      have h1 : p.chars.asymmetric.any (fun r => (c.table.lookupRole (r, false)).any affSet.contains) = true :=
        List.any_eq_true.mpr ⟨r, hr, by rw [hlk]; exact hlookAff hlk ha⟩
      simp [h1]
    · obtain ⟨ρ, hlk⟩ := Option.isSome_iff_exists.mp (hcore.charsCore.2.2.2 rs hrs).2.2.1
      have h1 : p.chars.disjoint.any (fun rs =>
          (c.table.lookupRole rs.1).any affSet.contains || (c.table.lookupRole rs.2).any affSet.contains) = true :=
        List.any_eq_true.mpr ⟨rs, hrs, by rw [hlk]; simp [hlookAff hlk ha]⟩
      simp [h1]
    · obtain ⟨ρ, hlk⟩ := Option.isSome_iff_exists.mp (hcore.charsCore.2.2.2 rs hrs).2.2.2
      have h1 : p.chars.disjoint.any (fun rs =>
          (c.table.lookupRole rs.1).any affSet.contains || (c.table.lookupRole rs.2).any affSet.contains) = true :=
        List.any_eq_true.mpr ⟨rs, hrs, by rw [hlk]; simp [hlookAff hlk ha]⟩
      simp [h1]
    · have hcc := hcore.conceptsCore k hklt
      rw [hck] at hcc
      obtain ⟨ρ, hlk⟩ := Option.isSome_iff_exists.mp hcc.2
      simp [selfCharAffected_of hklt hck hpos hlk (hlookAff hlk ha)]
  have hvAll : ∀ v, ActiveNode st crit v → _ := fun v hv => by
    have h1 := parAllRangeC_sound hnodes v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv ρ hρ
    have h1 := allHashSet_sound (hvAll v hv).1.1.1.1.1.1.1 ρ hρ
    simp only [Bool.and_eq_true] at h1
    exact decide_eq_true_eq.mp h1.1.1
  · intro v hv ρ hρ s hs
    have h1 := allHashSet_sound (hvAll v hv).1.1.1.1.1.1.1 ρ hρ
    simp only [Bool.and_eq_true] at h1
    exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.1.2 s hs)
  · intro v hv ρ hρ
    have h1 := allHashSet_sound (hvAll v hv).1.1.1.1.1.1.1 ρ hρ
    simp only [Bool.and_eq_true] at h1
    exact Std.HashSet.contains_iff_mem.mp h1.2
  · intro v hv r hr ρ hlk
    have h1 := List.all_eq_true.mp (hvAll v hv).1.1.1.1.1.1.2 r hr
    rw [hlk] at h1; dsimp only at h1
    exact Std.HashSet.contains_iff_mem.mp h1
  · intro v hv r hr ρ hlk hmem
    have h1 := List.all_eq_true.mp (hvAll v hv).1.1.1.1.1.2 r hr
    rw [hlk] at h1; dsimp only at h1
    rw [Std.HashSet.contains_iff_mem.mpr hmem] at h1; cases h1
  · intro v hv r hr ρ hlk hmem
    have h1 := List.all_eq_true.mp (hvAll v hv).1.1.1.1.2 r hr
    rw [hlk] at h1; dsimp only at h1
    rw [Std.HashSet.contains_iff_mem.mpr hmem] at h1; cases h1
  · intro v hv rs hrs a b hlka hlkb ⟨ha, hb⟩
    have h1 := List.all_eq_true.mp (hvAll v hv).1.1.1.2 rs hrs
    rw [hlka, hlkb] at h1; dsimp only at h1
    rw [Std.HashSet.contains_iff_mem.mpr ha, Std.HashSet.contains_iff_mem.mpr hb] at h1
    cases h1
  · intro v hv e he r hr ρ hlk
    have h1 := array_all_sound (hvAll v hv).1.1.2 e he
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.1.1.1 r hr
    rw [hlk] at h2; dsimp only at h2
    exact hpairNot h2
  · intro v hv e he rs hrs a b hlka hlkb
    have h1 := array_all_sound (hvAll v hv).1.1.2 e he
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.1.1.2 rs hrs
    rw [hlka, hlkb] at h2; dsimp only at h2
    obtain ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.mp h2
    exact ⟨hpairNot h2a, hpairNot h2b⟩
  · intro v hv e₁ he₁ e₂ he₂ hgrp hne
    have hgc := (hvAll v hv).1.2
    by_cases hcp : (!p.chars.asymmetric.isEmpty || !p.chars.disjoint.isEmpty) = true
    · simp only [hcp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hgc
      obtain ⟨hbyOk, hallMap⟩ := hgc
      obtain ⟨i₁, hi₁, rfl⟩ := array_mem_toList_iff.mp he₁
      obtain ⟨i₂, hi₂, rfl⟩ := array_mem_toList_iff.mp he₂
      have hiNe : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      have h1in := allRange_sound hbyOk i₁ hi₁
      simp only [hi₁, ↓reduceDIte] at h1in
      have h2in := allRange_sound hbyOk i₂ hi₂
      simp only [hi₂, ↓reduceDIte] at h2in
      have h1m := mem_of_contains_array h1in
      have h2m := mem_of_contains_array (hgrp ▸ h2in)
      let byGrp : Std.HashMap Nat (Array Nat) := Id.run do
        let mut m : Std.HashMap Nat (Array Nat) := {}
        for idx in [0:(st.out.getD v #[]).size] do
          m := mapPush m (st.out.getD v #[])[idx]!.group idx
        return m
      change i₁ ∈ (byGrp.getD (st.out.getD v #[])[i₁].group #[]).toList at h1m
      change i₂ ∈ (byGrp.getD (st.out.getD v #[])[i₁].group #[]).toList at h2m
      cases hget : byGrp[(st.out.getD v #[])[i₁].group]? with
      | none =>
        rw [Std.HashMap.getD_eq_getD_getElem?, hget] at h1m
        simp at h1m
      | some grp =>
        simp only [Std.HashMap.getD_eq_getD_getElem?, hget, Option.getD_some] at h1m h2m
        have hpair := array_all_sound (array_all_sound (allHashMap_sound hallMap _ grp hget) i₁ h1m) i₂ h2m
        have hneB : (i₁ == i₂) = false := beq_false_of_ne hiNe
        simp only [hneB, Bool.false_eq_true, ↓reduceIte, Array.getElem?_eq_getElem hi₁,
          Array.getElem?_eq_getElem hi₂, Bool.and_eq_true] at hpair
        refine ⟨fun r hr ρ hlk => ?_, fun rs hrs a b hlka hlkb => ?_⟩
        · have h3 := List.all_eq_true.mp hpair.1 r hr; rw [hlk] at h3; dsimp only at h3; exact hpairNot h3
        · have h3 := List.all_eq_true.mp hpair.2 rs hrs; rw [hlka, hlkb] at h3; dsimp only at h3
          obtain ⟨h3a, h3b⟩ := Bool.and_eq_true_iff.mp h3
          exact ⟨hpairNot h3a, hpairNot h3b⟩
    · have hemp : p.chars.asymmetric = [] ∧ p.chars.disjoint = [] := by
        have hcp' : p.chars.asymmetric.isEmpty = true ∧ p.chars.disjoint.isEmpty = true := by
          cases ha : p.chars.asymmetric.isEmpty <;> cases hd : p.chars.disjoint.isEmpty
          · rw [ha, hd] at hcp; exact absurd rfl hcp
          · rw [ha, hd] at hcp; exact absurd rfl hcp
          · rw [ha, hd] at hcp; exact absurd rfl hcp
          · exact ⟨rfl, rfl⟩
        exact ⟨List.isEmpty_iff.mp hcp'.1, List.isEmpty_iff.mp hcp'.2⟩
      exact ⟨fun r hr => by rw [hemp.1] at hr; simp at hr,
             fun rs hrs => by rw [hemp.2] at hrs; simp at hrs⟩
  · have hcpEmpty : (!p.chars.asymmetric.isEmpty || !p.chars.disjoint.isEmpty) = false →
        p.chars.asymmetric = [] ∧ p.chars.disjoint = [] := by
      intro hcp
      have hcp' : p.chars.asymmetric.isEmpty = true ∧ p.chars.disjoint.isEmpty = true := by
        cases ha : p.chars.asymmetric.isEmpty <;> cases hd : p.chars.disjoint.isEmpty
        · rw [ha, hd] at hcp; cases hcp
        · rw [ha, hd] at hcp; cases hcp
        · rw [ha, hd] at hcp; cases hcp
        · exact ⟨rfl, rfl⟩
      exact ⟨List.isEmpty_iff.mp hcp'.1, List.isEmpty_iff.mp hcp'.2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv e he hnomV hnomT hcanEq
      have h1 := array_all_sound (hvAll v hv).1.1.2 e he
      simp only [Bool.and_eq_true] at h1
      have hnomVB : hasPosNomArr c st v = true := (hasPosNomArr_iff c (hll v hv)).mpr hnomV
      have hnomTB : hasPosNomArr c st e.target = true :=
        (hasPosNomArr_iff c (hll e.target (hactOut v hv e he))).mpr hnomT
      have hcanB : (canonNom c st crit v != canonNom c st crit e.target) = false := by
        simp [hcanEq]
      have h2 := h1.1.2
      simp only [hnomVB, hnomTB, hcanB, Bool.not_true, Bool.or_false, Bool.false_eq_true,
        ↓reduceIte, Bool.and_eq_true] at h2
      rcases h2 with ⟨⟨⟨hasym, hdisj⟩, hirref⟩, hself⟩
      refine ⟨fun r hr ρ hlk => ?_, fun rs hrs a b hlka hlkb => ?_, fun r hr ρ hlk => ?_,
        fun r pos ⟨k, hklt, hck⟩ ρ hlk => ?_⟩
      · have h3 := List.all_eq_true.mp hasym r hr; rw [hlk] at h3; dsimp only at h3
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h3
        exact ⟨hmemNot ha, hmemNot hb⟩
      · have h3 := List.all_eq_true.mp hdisj rs hrs; rw [hlka, hlkb] at h3; dsimp only at h3
        simp only [Bool.and_eq_true] at h3
        exact ⟨hmemNot h3.1.1.1, hmemNot h3.1.1.2, hmemNot h3.1.2, hmemNot h3.2⟩
      · have h3 := List.all_eq_true.mp hirref r hr; rw [hlk] at h3; dsimp only at h3
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h3
        exact ⟨hmemNot ha, hmemNot hb⟩
      · have hsc := allRange_sound hselfComp k hklt
        rw [hck] at hsc; dsimp only at hsc
        rw [hlk] at hsc; dsimp only at hsc
        have h3 := array_all_sound hself ρ (mem_of_contains_array hsc)
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h3
        exact ⟨hmemNot ha, hmemNot hb⟩
    · intro v hv e₁ he₁ e₂ he₂ hnom₁ hnom₂ hcanEq
      cases hcp : (!p.chars.asymmetric.isEmpty || !p.chars.disjoint.isEmpty) with
      | false =>
        have hemp := hcpEmpty hcp
        exact ⟨fun r hr => by rw [hemp.1] at hr; simp at hr,
               fun rs hrs => by rw [hemp.2] at hrs; simp at hrs⟩
      | true =>
        have h1 := array_all_sound (hvAll v hv).1.1.2 e₁ he₁
        simp only [Bool.and_eq_true] at h1
        have hnom1B : hasPosNomArr c st e₁.target = true :=
          (hasPosNomArr_iff c (hll e₁.target (hactOut v hv e₁ he₁))).mpr hnom₁
        have hnom2B : hasPosNomArr c st e₂.target = true :=
          (hasPosNomArr_iff c (hll e₂.target (hactOut v hv e₂ he₂))).mpr hnom₂
        have hnp := h1.2
        simp only [hcp, hnom1B, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hnp
        have hsame := array_all_sound hnp.1.1 e₂ he₂
        have hcanB : (canonNom c st crit e₂.target != canonNom c st crit e₁.target) = false := by
          simp [hcanEq]
        simp only [hnom2B, hcanB, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hsame
        refine ⟨fun r hr ρ hlk => ?_, fun rs hrs a b hlka hlkb => ?_⟩
        · have h3 := List.all_eq_true.mp hsame.1 r hr; rw [hlk] at h3; dsimp only at h3
          exact hpairNot h3
        · have h3 := List.all_eq_true.mp hsame.2 rs hrs; rw [hlka, hlkb] at h3; dsimp only at h3
          obtain ⟨h3a, h3b⟩ := Bool.and_eq_true_iff.mp h3
          exact ⟨hpairNot h3a, hpairNot h3b⟩
    · intro v hv e he hnomE u hu hnomU hcanEq e_in he_in htgt
      cases hcp : (!p.chars.asymmetric.isEmpty || !p.chars.disjoint.isEmpty) with
      | false =>
        have hemp := hcpEmpty hcp
        exact ⟨fun r hr => by rw [hemp.1] at hr; simp at hr,
               fun rs hrs => by rw [hemp.2] at hrs; simp at hrs⟩
      | true =>
        have h1 := array_all_sound (hvAll v hv).1.1.2 e he
        simp only [Bool.and_eq_true] at h1
        have hnomEB : hasPosNomArr c st e.target = true :=
          (hasPosNomArr_iff c (hll e.target (hactOut v hv e he))).mpr hnomE
        have hnomUB : hasPosNomArr c st u = true := (hasPosNomArr_iff c (hll u hu)).mpr hnomU
        have hactU : isActive st crit u = true := isActive_iff.mpr hu
        have hnp := h1.2
        simp only [hcp, hnomEB, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hnp
        have hinMem : (e_in.role, u) ∈ (st.inn.getD v #[]).toList := by
          have := (houtWf u hu e_in he_in).2.2.2.1
          rwa [htgt] at this
        have hinn := array_all_sound hnp.1.2 (e_in.role, u) hinMem
        have hcanB : (canonNom c st crit u != canonNom c st crit e.target) = false := by
          simp [hcanEq]
        simp only [hactU, hnomUB, hcanB, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hinn
        refine ⟨fun r hr ρ hlk => ?_, fun rs hrs a b hlka hlkb => ?_⟩
        · have h3 := List.all_eq_true.mp hinn.1 r hr; rw [hlk] at h3; dsimp only at h3
          obtain ⟨h3a, h3b⟩ := Bool.and_eq_true_iff.mp h3
          exact ⟨hpairNot h3a, hpairNot h3b⟩
        · have h3 := List.all_eq_true.mp hinn.2 rs hrs; rw [hlka, hlkb] at h3; dsimp only at h3
          simp only [Bool.and_eq_true] at h3
          exact ⟨hpairNot h3.1.1.1, hpairNot h3.1.1.2, hpairNot h3.1.2, hpairNot h3.2⟩
    · intro v₁ hv₁ hnomV₁ e₁ he₁ hnomT₁ v₂ hv₂ hnomV₂ e₂ he₂ hnomT₂ hcan1 hcan2
      cases hcp : (!p.chars.asymmetric.isEmpty || !p.chars.disjoint.isEmpty) with
      | false =>
        have hemp := hcpEmpty hcp
        exact ⟨fun r hr => by rw [hemp.1] at hr; simp at hr,
               fun rs hrs => by rw [hemp.2] at hrs; simp at hrs⟩
      | true =>
        have h1 := array_all_sound (hvAll v₁ hv₁).1.1.2 e₁ he₁
        simp only [Bool.and_eq_true] at h1
        have hnomV1B : hasPosNomArr c st v₁ = true := (hasPosNomArr_iff c (hll v₁ hv₁)).mpr hnomV₁
        have hnomT1B : hasPosNomArr c st e₁.target = true :=
          (hasPosNomArr_iff c (hll e₁.target (hactOut v₁ hv₁ e₁ he₁))).mpr hnomT₁
        have hnomV2B : hasPosNomArr c st v₂ = true := (hasPosNomArr_iff c (hll v₂ hv₂)).mpr hnomV₂
        have hnomT2B : hasPosNomArr c st e₂.target = true :=
          (hasPosNomArr_iff c (hll e₂.target (hactOut v₂ hv₂ e₂ he₂))).mpr hnomT₂
        have hnp := h1.2
        simp only [hcp, hnomT1B, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hnp
        have hopp := hnp.2
        simp only [hnomV1B, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hopp
        simp only [hcp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnomPairComp
        have hpc2 := allRange_sound hnomPairComp v₂ hv₂.1
        have hactV2 : isActive st crit v₂ = true := isActive_iff.mpr hv₂
        simp only [hactV2, hnomV2B, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hpc2
        have he2in := array_all_sound hpc2 e₂ he₂
        simp only [hnomT2B, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he2in
        rw [← hcan2, ← hcan1] at he2in
        have hpair := array_all_sound hopp e₂.role (mem_of_contains_array he2in)
        simp only [Bool.and_eq_true] at hpair
        refine ⟨fun r hr ρ hlk => ?_, fun rs hrs a b hlka hlkb => ?_⟩
        · have h3 := List.all_eq_true.mp hpair.1 r hr; rw [hlk] at h3; dsimp only at h3
          obtain ⟨h3a, h3b⟩ := Bool.and_eq_true_iff.mp h3
          exact ⟨hpairNot h3a, hpairNot h3b⟩
        · have h3 := List.all_eq_true.mp hpair.2 rs hrs; rw [hlka, hlkb] at h3; dsimp only at h3
          obtain ⟨h3a, h3b⟩ := Bool.and_eq_true_iff.mp h3
          exact ⟨hpairNot h3a, hpairNot h3b⟩
  · intro v hv hns
    have hnsB := hnsTrue hns
    have hnsOk := (hvAll v hv).2
    simp only [hnsB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hnsOk
    exact ⟨Array.isEmpty_iff.mp hnsOk.1.1, Array.isEmpty_iff.mp hnsOk.1.2,
      not_mem_of_hashSet_isEmpty hnsOk.2⟩

/-- Helper: check a predicate over all `GraphStep`s from node `w`, ensuring role ids are in bounds. -/
def allGraphSteps (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (w : Nat)
    (f : Bool → Nat → Nat → Bool) : Bool :=
  let rsz := c.table.roles.size
  (st.out.getD w #[]).all (fun e => decide (e.role < rsz) && f true e.role e.target) &&
  (st.inn.getD w #[]).all (fun p => decide (p.1 < rsz) && f false (ix.inverse.getD p.1 p.1) p.2) &&
  allHashSet (st.loops.getD w {}) (fun ρ => decide (ρ < rsz) && f false ρ w)

theorem allGraphSteps_sound (c : CoreTBox p) {st : State} {w : Nat}
    {f : Bool → Nat → Nat → Bool}
    (h : allGraphSteps c c.index st w f = true)
    {fwd : Bool} {ρ u : Nat} (hstep : GraphStep c st w fwd ρ u) :
    ρ < c.table.roles.size ∧ f fwd ρ u = true := by
  unfold allGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hout, hinn⟩, hloop⟩
  rcases hstep with ⟨rfl, e, he, rfl, rfl⟩ | ⟨rfl, ρ_in, hin, rfl⟩ | ⟨rfl, rfl, hlo⟩
  · have h1 := Bool.and_eq_true_iff.mp (array_all_sound hout e he)
    exact ⟨decide_eq_true_eq.mp h1.1, h1.2⟩
  · have h1 := Bool.and_eq_true_iff.mp (array_all_sound hinn (ρ_in, u) hin)
    exact ⟨(c.index_inverse_sound (decide_eq_true_eq.mp h1.1)).1, h1.2⟩
  · have h1 := Bool.and_eq_true_iff.mp (allHashSet_sound hloop ρ hlo)
    exact ⟨decide_eq_true_eq.mp h1.1, h1.2⟩

/-- Precomputed nominal-collapse table for active nodes: `canonArr[v] = canonNom v` and
    `members[r]` lists every active `v` with `canonNom v = r`. -/
structure NomCanonTable where
  canonArr : Array Nat
  members : Array (Array Nat)

def buildNomCanonTable (c : CoreTBox p) (st : State) (crit : Array Bool) : NomCanonTable := Id.run do
  let n := st.rep.size
  let mut cArr : Array Nat := Array.range n
  let mut members : Array (Array Nat) := Array.replicate n #[]
  for v in [0:n] do
    if !isActive st crit v then continue
    let r := canonNom c st crit v
    cArr := cArr.set! v r
    members := members.modify r (·.push v)
  return { canonArr := cArr, members }

def checkNomCanonTable (c : CoreTBox p) (st : State) (crit : Array Bool)
    (tbl : NomCanonTable) : Bool :=
  parAllRangeC st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let r := canonNom c st crit v
      tbl.canonArr.getD v v == r &&
      (tbl.members.getD r #[]).contains v

theorem checkNomCanonTable_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {tbl : NomCanonTable} (h : checkNomCanonTable c st crit tbl = true) :
    (∀ v, ActiveNode st crit v → tbl.canonArr.getD v v = canonNom c st crit v) ∧
    (∀ v, ActiveNode st crit v → v ∈ (tbl.members.getD (canonNom c st crit v) #[]).toList) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have h1 := parAllRangeC_sound h v hv.1
    rw [isActive_iff.mpr hv, Bool.not_true, ite_eq_right (by decide)] at h1
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1
  · have h1 := parAllRangeC_sound h v hv.1
    rw [isActive_iff.mpr hv, Bool.not_true, ite_eq_right (by decide)] at h1
    exact mem_of_contains_array (Bool.and_eq_true_iff.mp h1).2

/-- Helper: check a predicate over all `CanonGraphStep`s from canonical node `u`. -/
@[inline] def allCanonGraphSteps (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (tbl : NomCanonTable) (u : Nat) (f : Nat → Nat → Bool) : Bool :=
  allHashSet (st.loops.getD u {}) (fun a => f a u) &&
  (st.out.getD u #[]).all (fun e => !isActive st crit e.target || f e.role (tbl.canonArr.getD e.target e.target)) &&
  (tbl.members.getD u #[]).all (fun w =>
    (st.inn.getD w #[]).all (fun p => f (ix.inverse.getD p.1 p.1) p.2))

theorem allCanonGraphSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {tbl : NomCanonTable} {u : Nat} {f : Nat → Nat → Bool}
    (htbl : checkNomCanonTable c st crit tbl = true)
    (h : allCanonGraphSteps c.index st crit tbl u f = true)
    {a u' : Nat} (hstep : CanonGraphStep c st crit u a u') :
    f a u' = true := by
  obtain ⟨hcan, hmem⟩ := checkNomCanonTable_sound c htbl
  unfold allCanonGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hloop, hout⟩, hinn⟩
  rcases hstep with ⟨rfl, hlo⟩ | ⟨e, he, htAct, rfl, rfl⟩ | ⟨w, ρ_in, hwAct, hwCan, hin, rfl⟩
  · exact allHashSet_sound hloop a hlo
  · have h1 := array_all_sound hout e he
    rw [isActive_iff.mpr htAct, Bool.not_true, Bool.false_or, hcan e.target htAct] at h1
    exact h1
  · have hwMem : w ∈ (tbl.members.getD u #[]).toList := hwCan ▸ hmem w hwAct
    exact array_all_sound (array_all_sound hinn w hwMem) (ρ_in, u') hin

/-- Helper: check a predicate over all `CanonRevGraphStep`s from canonical node `u'`. -/
@[inline] def allCanonRevGraphSteps (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (tbl : NomCanonTable) (u' : Nat) (f : Nat → Nat → Bool) : Bool :=
  allHashSet (st.loops.getD u' {}) (fun a => f a u') &&
  (tbl.members.getD u' #[]).all (fun w =>
    (st.inn.getD w #[]).all (fun p => f p.1 p.2)) &&
  (st.out.getD u' #[]).all (fun e =>
    !isActive st crit e.target || f (ix.inverse.getD e.role e.role) (tbl.canonArr.getD e.target e.target))

theorem allCanonRevGraphSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {tbl : NomCanonTable} {u' : Nat} {f : Nat → Nat → Bool}
    (htbl : checkNomCanonTable c st crit tbl = true)
    (h : allCanonRevGraphSteps c.index st crit tbl u' f = true)
    {a u : Nat} (hstep : CanonRevGraphStep c st crit u' a u) :
    f a u = true := by
  obtain ⟨hcan, hmem⟩ := checkNomCanonTable_sound c htbl
  unfold allCanonRevGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hloop, hinn⟩, hout⟩
  rcases hstep with ⟨rfl, hlo⟩ | ⟨w, hwAct, hwCan, hin⟩ | ⟨e, he, htAct, rfl, rfl⟩
  · exact allHashSet_sound hloop a hlo
  · have hwMem : w ∈ (tbl.members.getD u' #[]).toList := hwCan ▸ hmem w hwAct
    exact array_all_sound (array_all_sound hinn w hwMem) (a, u) hin
  · have h1 := array_all_sound hout e he
    rw [isActive_iff.mpr htAct, Bool.not_true, Bool.false_or, hcan e.target htAct] at h1
    exact h1

theorem mem_getD_hashMap_hashSet {α β : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] [BEq β] [Hashable β]
    {m : Std.HashMap α (Std.HashSet β)} {k : α} {x : β}
    (h : x ∈ m.getD k {}) : ∃ s, m[k]? = some s ∧ x ∈ s := by
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  cases hk : m[k]? with
  | none =>
    rw [hk] at h
    exact absurd h (by simp)
  | some s =>
    rw [hk] at h
    exact ⟨s, rfl, h⟩

/-- Untrusted multi-source forward BFS computing reachable canonical `(u, q)` pairs per active
    chain-affected universal `(ρ', g)` over nominal-collapsed graph steps. -/
def buildChainAllVis (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) (auto : RoleAuto) (nomTbl : NomCanonTable) :
    Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := Id.run do
  let t := c.table
  let n := st.rep.size
  let canonOf (u : Nat) : Nat := nomTbl.canonArr.getD u u
  let mut rootsByPair : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for v in [0:n] do
    if !isActive st crit v then continue
    if !hasPosNomArr c st v &&
        (st.out.getD v #[]).isEmpty && (st.inn.getD v #[]).isEmpty && (st.loops.getD v {}).isEmpty then
      continue
    let cv := canonOf v
    for j in st.labelList.getD v #[] do
      if let .all ρ' g := t.nodes.getD j .top then
        if affSet.contains ρ' then
          rootsByPair := rootsByPair.alter (ρ', g) fun o => some ((o.getD #[]).push cv)
  let mut out : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := {}
  for ((ρ', g), roots) in rootsByPair do
    let q0 := auto.init.getD ρ' 0
    let step0 := auto.step.getD q0 {}
    if step0.isEmpty then continue
    let mut vis : Std.HashSet (Nat × Nat) := {}
    let mut queue : Array (Nat × Nat) := #[]
    for cv in roots do
      for e in st.out.getD cv #[] do
        if isActive st crit e.target then
          let cu' := canonOf e.target
          if let some q' := step0[e.role]? then
            if !vis.contains (cu', q') then
              vis := vis.insert (cu', q'); queue := queue.push (cu', q')
      for w in nomTbl.members.getD cv #[] do
        for (ρ_in, u') in st.inn.getD w #[] do
          if isActive st crit u' && canonOf u' == u' then
            let a := ix.inverse.getD ρ_in ρ_in
            if let some q' := step0[a]? then
              if !vis.contains (u', q') then
                vis := vis.insert (u', q'); queue := queue.push (u', q')
      for a in st.loops.getD cv {} do
        if let some q' := step0[a]? then
          if !vis.contains (cv, q') then
            vis := vis.insert (cv, q'); queue := queue.push (cv, q')
    let mut head := 0
    while head < queue.size do
      let (u, q) := queue[head]!
      head := head + 1
      let stepQ := auto.step.getD q {}
      if stepQ.isEmpty then continue
      for e in st.out.getD u #[] do
        if isActive st crit e.target then
          let cu' := canonOf e.target
          if let some q' := stepQ[e.role]? then
            if !vis.contains (cu', q') then
              vis := vis.insert (cu', q'); queue := queue.push (cu', q')
      for w in nomTbl.members.getD u #[] do
        for (ρ_in, u') in st.inn.getD w #[] do
          if isActive st crit u' && canonOf u' == u' then
            let a := ix.inverse.getD ρ_in ρ_in
            if let some q' := stepQ[a]? then
              if !vis.contains (u', q') then
                vis := vis.insert (u', q'); queue := queue.push (u', q')
      for a in st.loops.getD u {} do
        if let some q' := stepQ[a]? then
          if !vis.contains (u, q') then
            vis := vis.insert (u, q'); queue := queue.push (u, q')
    if !vis.isEmpty then
      out := out.insert (ρ', g) vis
  return out

/-- Helper: check `¬ hasPosNom c st w` for any node `w` (even if `w` is not active). -/
def noPosNomHashSet (c : CoreTBox p) (st : State) (w : Nat) : Bool :=
  allHashSet (st.labels.getD w {}) fun j =>
    !(decide (j < c.table.concepts.size) &&
      match c.concept j with
      | .nom _ true => true
      | _ => false)

theorem noPosNomHashSet_sound (c : CoreTBox p) {st : State} {w : Nat}
    (h : noPosNomHashSet c st w = true) : ¬ hasPosNom c st w := by
  rintro ⟨j, hj, hjlt, a, hcj⟩
  have h1 := allHashSet_sound h j hj
  simp [hjlt, hcj] at h1

/-- Helper: check `allChainClosed` obligations for one `(v, ρ', g)` with `ρ' ∈ affSet`. -/
def checkChainAll (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (v ρ' g : Nat) : Bool :=
  let t := c.table
  p.chains.all fun ch =>
    [false, true].all fun b =>
      match t.lookupRole (ch.head, false) with
      | none => false
      | some h =>
        let hb := if b then ix.inverse.getD h h else h
        if !(ix.superRoles.getD hb #[]).contains ρ' then true
        else
          let word := if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body
          match word with
          | r₁ :: r₂ :: rest =>
            match t.lookupRole r₁, t.lookupRole r₂ with
            | some id₁, some id₂ =>
              let isTrans := ch.body == [(ch.head, false), (ch.head, false)]
              allGraphSteps c ix st v fun fwd₁ ρ₁ u₁ =>
                !(ix.superRoles.getD ρ₁ #[]).contains id₁ ||
                (noPosNomHashSet c st u₁ &&
                 allGraphSteps c ix st u₁ fun fwd₂ ρ₂ u₂ =>
                   !(ix.superRoles.getD ρ₂ #[]).contains id₂ ||
                   (!isTrans && rest.isEmpty && !fwd₁ && !fwd₂ && (st.labels.getD u₂ {}).contains g))
            | _, _ => false
          | _ => true

private def collectSatMinWitnesses (seen : List Nat) (okEdge : WitnessEdge → Bool) :
    List WitnessEdge → List WitnessEdge
  | [] => []
  | e :: es =>
    if okEdge e && !seen.contains e.group then
      e :: collectSatMinWitnesses (e.group :: seen) okEdge es
    else
      collectSatMinWitnesses seen okEdge es

private theorem collectSatMinWitnesses_spec (okEdge : WitnessEdge → Bool) :
    ∀ (l : List WitnessEdge) (seen : List Nat),
      let r := collectSatMinWitnesses seen okEdge l
      (r.map (·.group)).Nodup ∧
      (∀ e ∈ r, e ∈ l ∧ okEdge e = true ∧ e.group ∉ seen) := by
  intro l
  induction l with
  | nil => intro seen; exact ⟨List.nodup_nil, fun _ h => by simp [collectSatMinWitnesses] at h⟩
  | cons e es ih =>
    intro seen
    simp only [collectSatMinWitnesses]
    split
    · rename_i hcond
      obtain ⟨hok, hnotC⟩ := Bool.and_eq_true_iff.mp hcond
      have hnotS : e.group ∉ seen := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at hnotC; cases hnotC
      obtain ⟨hnd, hmem⟩ := ih (e.group :: seen)
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hm
        obtain ⟨e', he', hgeq⟩ := List.mem_map.mp hm
        exact (hmem e' he').2.2 (hgeq.symm ▸ List.mem_cons_self ..)
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | htl
        · exact ⟨List.mem_cons_self .., hok, hnotS⟩
        · obtain ⟨heEs, hok', hnotIn⟩ := hmem e' htl
          exact ⟨List.mem_cons_of_mem _ heEs, hok', fun hm => hnotIn (List.mem_cons_of_mem _ hm)⟩
    · obtain ⟨hnd, hmem⟩ := ih seen
      exact ⟨hnd, fun e' he' => let h := hmem e' he'; ⟨List.mem_cons_of_mem _ h.1, h.2.1, h.2.2⟩⟩

/-- Successor / self-loop witnessing of `∃ρ.f` at `v` (no predecessor). -/
def someOldB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (v ρ f : Nat) : Bool :=
  ((st.loops.getD v {}).contains ρ && (st.labels.getD v {}).contains f) ||
  (st.out.getD v #[]).any fun e =>
    (ix.superRoles.getD e.role #[]).contains ρ && (st.labels.getD e.target {}).contains f

theorem someOldB_sound {c : CoreTBox p} {st : State} {v ρ f : Nat}
    (h : someOldB c c.index st v ρ f = true) :
    (ρ ∈ st.loops.getD v {} ∧ f ∈ st.labels.getD v {}) ∨
    ∃ e ∈ (st.out.getD v #[]).toList,
      ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {} := by
  unfold someOldB at h
  rcases Bool.or_eq_true_iff.mp h with hlo | hex
  · obtain ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp hlo
    exact .inl ⟨Std.HashSet.contains_iff_mem.mp h1a, Std.HashSet.contains_iff_mem.mp h1b⟩
  · obtain ⟨idx, hidx, hcond⟩ := Array.any_eq_true.mp hex
    obtain ⟨hsup, hf⟩ := Bool.and_eq_true_iff.mp hcond
    exact .inr ⟨(st.out.getD v #[])[idx], array_mem_toList_iff.mpr ⟨idx, hidx, rfl⟩,
      mem_of_contains_array hsup, Std.HashSet.contains_iff_mem.mp hf⟩

/-- Successor / self-loop witnessing of `≥ cnt ρ.f` at `v` (`MinOld` with non-nominal groups). -/
def minOldB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (v cnt ρ f : Nat) : Bool :=
  let lab := st.labels.getD v {}
  let edges := st.out.getD v #[]
  (cnt == 1 && (st.loops.getD v {}).contains ρ && lab.contains f) ||
  (cnt == 1 && edges.any fun e =>
    (ix.superRoles.getD e.role #[]).contains ρ && (st.labels.getD e.target {}).contains f) ||
  edges.any (fun e => e.role == ρ && e.filler == f && decide (e.count ≥ cnt)) ||
  decide ((collectSatMinWitnesses [] (fun e =>
    !hasPosNomArr c st e.target &&
    (ix.superRoles.getD e.role #[]).contains ρ &&
    (st.labels.getD e.target {}).contains f) edges.toList).foldl (fun acc e => acc + e.count) 0 ≥ cnt)

theorem minOldB_sound {c : CoreTBox p} {st : State} {crit : Array Bool} {v cnt ρ f : Nat}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (hv : ActiveNode st crit v) (h : minOldB c c.index st v cnt ρ f = true) :
    MinOld c st crit v cnt ρ f := by
  unfold minOldB at h
  dsimp only at h
  rcases Bool.or_eq_true_iff.mp h with h123 | h4
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with hlo | hex
      · simp only [Bool.and_eq_true, beq_iff_eq] at hlo
        exact .inl ⟨hlo.1.1, Std.HashSet.contains_iff_mem.mp hlo.1.2, Std.HashSet.contains_iff_mem.mp hlo.2⟩
      · obtain ⟨hc1, hex'⟩ := Bool.and_eq_true_iff.mp hex
        obtain ⟨idx, hidx, hcond⟩ := Array.any_eq_true.mp hex'
        obtain ⟨hsup, hf⟩ := Bool.and_eq_true_iff.mp hcond
        exact .inr (.inl ⟨beq_iff_eq.mp hc1, (st.out.getD v #[])[idx],
          array_mem_toList_iff.mpr ⟨idx, hidx, rfl⟩,
          mem_of_contains_array hsup, Std.HashSet.contains_iff_mem.mp hf⟩)
    · obtain ⟨idx, hidx, hcond⟩ := Array.any_eq_true.mp h3
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      exact .inr (.inr (.inl ⟨(st.out.getD v #[])[idx], array_mem_toList_iff.mpr ⟨idx, hidx, rfl⟩,
        hcond.1.1, hcond.1.2, hcond.2⟩))
  · let okE : WitnessEdge → Bool := fun e =>
      !hasPosNomArr c st e.target &&
      (c.index.superRoles.getD e.role #[]).contains ρ &&
      (st.labels.getD e.target {}).contains f
    let es := collectSatMinWitnesses [] okE (st.out.getD v #[]).toList
    obtain ⟨hnd, hmem⟩ := collectSatMinWitnesses_spec okE (st.out.getD v #[]).toList []
    refine .inr (.inr (.inr ⟨es, [], hnd, fun e heEs => ?_, List.nodup_nil, (fun _ h => by cases h),
      by simp only [List.length_nil, Nat.add_zero]; exact decide_eq_true_eq.mp h4⟩))
    obtain ⟨he, hok, _⟩ := hmem e heEs
    simp only [okE, Bool.and_eq_true] at hok
    refine ⟨he, mem_of_contains_array hok.1.2, Std.HashSet.contains_iff_mem.mp hok.2, ?_⟩
    intro hnom
    have htAct := hactOut v hv e he
    have htrue := (hasPosNomArr_iff c (hll e.target htAct)).mpr hnom
    rw [htrue] at hok; cases hok.1.1

/-- Like `collectSatMinWitnesses`, keyed by `key` (used with the canonical nominal node of the
    target, so the kept edges reach pairwise distinct nominal classes). -/
private def collectSatMinKeyed (key : WitnessEdge → Nat) (seen : List Nat) (okEdge : WitnessEdge → Bool) :
    List WitnessEdge → List WitnessEdge
  | [] => []
  | e :: es =>
    if okEdge e && !seen.contains (key e) then
      e :: collectSatMinKeyed key (key e :: seen) okEdge es
    else
      collectSatMinKeyed key seen okEdge es

private theorem collectSatMinKeyed_spec (key : WitnessEdge → Nat) (okEdge : WitnessEdge → Bool) :
    ∀ (l : List WitnessEdge) (seen : List Nat),
      let r := collectSatMinKeyed key seen okEdge l
      (r.map key).Nodup ∧
      (∀ e ∈ r, e ∈ l ∧ okEdge e = true ∧ key e ∉ seen) := by
  intro l
  induction l with
  | nil => intro seen; exact ⟨List.nodup_nil, fun _ h => by simp [collectSatMinKeyed] at h⟩
  | cons e es ih =>
    intro seen
    simp only [collectSatMinKeyed]
    split
    · rename_i hcond
      obtain ⟨hok, hnotC⟩ := Bool.and_eq_true_iff.mp hcond
      have hnotS : key e ∉ seen := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at hnotC; cases hnotC
      obtain ⟨hnd, hmem⟩ := ih (key e :: seen)
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hm
        obtain ⟨e', he', hkeq⟩ := List.mem_map.mp hm
        exact (hmem e' he').2.2 (hkeq.symm ▸ List.mem_cons_self ..)
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | htl
        · exact ⟨List.mem_cons_self .., hok, hnotS⟩
        · obtain ⟨heEs, hok', hnotIn⟩ := hmem e' htl
          exact ⟨List.mem_cons_of_mem _ heEs, hok', fun hm => hnotIn (List.mem_cons_of_mem _ hm)⟩
    · obtain ⟨hnd, hmem⟩ := ih seen
      exact ⟨hnd, fun e' he' => let h := hmem e' he'; ⟨List.mem_cons_of_mem _ h.1, h.2.1, h.2.2⟩⟩

/-- Successor witnessing of `≥ cnt ρ.f` at `v` that also counts nominal targets: non-nominal
    witnesses by distinct edge group (with their counts), plus one per distinct canonical
    nominal node (`MinOld`, last disjunct, with `esNom` non-empty). -/
def minOldNomB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (v cnt ρ f : Nat) : Bool :=
  let edges := (st.out.getD v #[]).toList
  let nonNom := (collectSatMinWitnesses [] (fun e =>
    !hasPosNomArr c st e.target &&
    (ix.superRoles.getD e.role #[]).contains ρ &&
    (st.labels.getD e.target {}).contains f) edges).foldl (fun acc e => acc + e.count) 0
  let nom := (collectSatMinKeyed (fun e => canonNom c st crit e.target) [] (fun e =>
    hasPosNomArr c st e.target &&
    (ix.superRoles.getD e.role #[]).contains ρ &&
    (st.labels.getD e.target {}).contains f) edges).length
  decide (nonNom + nom ≥ cnt)

theorem minOldNomB_sound {c : CoreTBox p} {st : State} {crit : Array Bool} {v cnt ρ f : Nat}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (hv : ActiveNode st crit v) (h : minOldNomB c c.index st crit v cnt ρ f = true) :
    MinOld c st crit v cnt ρ f := by
  unfold minOldNomB at h
  dsimp only at h
  let okE : WitnessEdge → Bool := fun e =>
    !hasPosNomArr c st e.target &&
    (c.index.superRoles.getD e.role #[]).contains ρ &&
    (st.labels.getD e.target {}).contains f
  let okN : WitnessEdge → Bool := fun e =>
    hasPosNomArr c st e.target &&
    (c.index.superRoles.getD e.role #[]).contains ρ &&
    (st.labels.getD e.target {}).contains f
  let key : WitnessEdge → Nat := fun e => canonNom c st crit e.target
  let es := collectSatMinWitnesses [] okE (st.out.getD v #[]).toList
  let esNom := collectSatMinKeyed key [] okN (st.out.getD v #[]).toList
  obtain ⟨hnd, hmem⟩ := collectSatMinWitnesses_spec okE (st.out.getD v #[]).toList []
  obtain ⟨hndN, hmemN⟩ := collectSatMinKeyed_spec key okN (st.out.getD v #[]).toList []
  refine .inr (.inr (.inr ⟨es, esNom, hnd, fun e heEs => ?_, hndN, fun e heN => ?_,
    decide_eq_true_eq.mp h⟩))
  · obtain ⟨he, hok, _⟩ := hmem e heEs
    simp only [okE, Bool.and_eq_true] at hok
    refine ⟨he, mem_of_contains_array hok.1.2, Std.HashSet.contains_iff_mem.mp hok.2, ?_⟩
    intro hnom
    have htrue := (hasPosNomArr_iff c (hll e.target (hactOut v hv e he))).mpr hnom
    rw [htrue] at hok; cases hok.1.1
  · obtain ⟨he, hok, _⟩ := hmemN e heN
    simp only [okN, Bool.and_eq_true] at hok
    exact ⟨he, mem_of_contains_array hok.1.2, Std.HashSet.contains_iff_mem.mp hok.2,
      (hasPosNomArr_iff c (hll e.target (hactOut v hv e he))).mp hok.1.1⟩

/-- Executable `PredSome`: `v` has no positive nominal, some active predecessor, and every active
    predecessor carries `f` along a role whose inverse is below `ρ`. -/
def predSomeB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool) (v ρ f : Nat) : Bool :=
  !hasPosNomArr c st v &&
  (st.inn.getD v #[]).any (fun q => isActive st crit q.2) &&
  (st.inn.getD v #[]).all fun q => !isActive st crit q.2 ||
    ((ix.superRoles.getD (ix.inverse.getD q.1 q.1) #[]).contains ρ && (st.labels.getD q.2 {}).contains f)

theorem predSomeB_sound {c : CoreTBox p} {st : State} {crit : Array Bool} {v ρ f : Nat}
    (hllv : ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (h : predSomeB c c.index st crit v ρ f = true) : PredSome c st crit v ρ f := by
  unfold predSomeB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hnom, hany⟩, hall⟩ := h
  refine ⟨fun hn => ?_, ?_, fun ρ' u hin hu => ?_⟩
  · rw [(hasPosNomArr_iff c hllv).mpr hn] at hnom; cases hnom
  · obtain ⟨idx, hidx, hcond⟩ := Array.any_eq_true.mp hany
    exact ⟨_, _, array_mem_toList_iff.mpr ⟨idx, hidx, rfl⟩, isActive_iff.mp hcond⟩
  · have h1 := array_all_sound hall (ρ', u) hin
    rw [isActive_iff.mpr hu, Bool.not_true, Bool.false_or] at h1
    obtain ⟨hsup, hf⟩ := Bool.and_eq_true_iff.mp h1
    exact ⟨Std.HashSet.contains_iff_mem.mp hf, .inl (mem_of_contains_array hsup)⟩

/-- Executable `PredMin`. -/
def predMinB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool) (v cnt ρ f : Nat) : Bool :=
  predSomeB c ix st crit v ρ f &&
  (decide (cnt ≤ 1) || (st.out.getD v #[]).any fun e =>
    (ix.superRoles.getD e.role #[]).contains ρ && (st.labels.getD e.target {}).contains f &&
    !hasPosNomArr c st e.target && decide (cnt ≤ e.count + 1))

theorem predMinB_sound {c : CoreTBox p} {st : State} {crit : Array Bool} {v cnt ρ f : Nat}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (hv : ActiveNode st crit v) (h : predMinB c c.index st crit v cnt ρ f = true) :
    PredMin c st crit v cnt ρ f := by
  unfold predMinB at h
  obtain ⟨hps, hrest⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨predSomeB_sound (hll v hv) hps, ?_⟩
  rcases Bool.or_eq_true_iff.mp hrest with hle | hex
  · exact .inl (decide_eq_true_eq.mp hle)
  · obtain ⟨idx, hidx, hcond⟩ := Array.any_eq_true.mp hex
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨hsup, hf⟩, hnn⟩, hcnt⟩ := hcond
    have he : (st.out.getD v #[])[idx] ∈ (st.out.getD v #[]).toList :=
      array_mem_toList_iff.mpr ⟨idx, hidx, rfl⟩
    refine .inr ⟨_, he, mem_of_contains_array hsup, Std.HashSet.contains_iff_mem.mp hf, fun hn => ?_, hcnt⟩
    rw [(hasPosNomArr_iff c (hll _ (hactOut v hv _ he))).mpr hn] at hnn; cases hnn

/-- Root condition, executable: every existential label of `v` is witnessed by a self-loop or an
    outgoing edge, so `v` can be the root of the tree unravelling (`rootSomeOk_of_rootOkB`). -/
def rootOkB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool) (v : Nat) : Bool :=
  (st.labelList.getD v #[]).all fun j =>
    match c.table.nodes.getD j .top with
    | .some ρ f => someOldB c ix st v ρ f
    | .min cnt ρ f => cnt == 0 || minOldB c ix st v cnt ρ f || minOldNomB c ix st crit v cnt ρ f
    | _ => true

theorem rootSomeOk_of_rootOkB {c : CoreTBox p} {st : State} {crit : Array Bool} {v : Nat}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (hv : ActiveNode st crit v) (h : rootOkB c c.index st crit v = true) : RootSomeOk c st crit v := by
  unfold rootOkB at h
  refine ⟨fun j hj ρ f hnd => ?_, fun j hj n ρ f hnd hn => ?_⟩
  · have h1 := array_all_sound h j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    exact someOldB_sound h1
  · have h1 := array_all_sound h j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    have hnz : (n == 0) = false := beq_false_of_ne (by omega)
    rw [hnz, Bool.false_or] at h1
    rcases Bool.or_eq_true_iff.mp h1 with h1 | h1
    · exact minOldB_sound hll hactOut hv h1
    · exact minOldNomB_sound hll hactOut hv h1


end Sabrina.OWL2.SatGraph.Verification
