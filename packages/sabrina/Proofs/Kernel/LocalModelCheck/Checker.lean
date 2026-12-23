import Sabrina.Kernel.LocalModelCheck.Checker
import Proofs.Kernel.LocalModelCheck.CertCtx

/-! Proofs about `Sabrina.Kernel.LocalModelCheck.Checker`. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

theorem collectMinWitnesses_spec (okEdge : LocalEdge → Bool) :
    ∀ (l : List LocalEdge) (seen : List Nat),
      let r := collectMinWitnesses seen okEdge l
      (r.map (·.group)).Nodup ∧
      (∀ e ∈ r, e ∈ l ∧ okEdge e = true ∧ e.group ∉ seen) := by
  intro l
  induction l with
  | nil => intro seen; exact ⟨List.nodup_nil, fun _ h => by simp [collectMinWitnesses] at h⟩
  | cons e es ih =>
    intro seen
    simp only [collectMinWitnesses]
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

theorem collectMinNomWitnesses_spec (keyOf : LocalEdge → Nat) (okEdge : LocalEdge → Bool) :
    ∀ (l : List LocalEdge) (seen : List Nat),
      let r := collectMinNomWitnesses seen keyOf okEdge l
      (r.map keyOf).Nodup ∧
      (∀ e ∈ r, e ∈ l ∧ okEdge e = true ∧ keyOf e ∉ seen) := by
  intro l
  induction l with
  | nil => intro seen; exact ⟨List.nodup_nil, fun _ h => by simp [collectMinNomWitnesses] at h⟩
  | cons e es ih =>
    intro seen
    simp only [collectMinNomWitnesses]
    split
    · rename_i hcond
      obtain ⟨hok, hnotC⟩ := Bool.and_eq_true_iff.mp hcond
      have hnotS : keyOf e ∉ seen := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at hnotC; cases hnotC
      obtain ⟨hnd, hmem⟩ := ih (keyOf e :: seen)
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

theorem checkExistFast_sound {ctx : LocalCertCtx} {r f k : Nat}
    {srcLL : Array Nat} {srcLab dstLab : Std.HashSet Nat}
    (hchk : checkExistFast ctx r srcLL srcLab dstLab = true)
    (hiff : ∀ j, j ∈ srcLL.toList ↔ j ∈ srcLab)
    (hfk : (f, k) ∈ (ctx.existByRole.getD r #[]).toList)
    (hfkF : k ∈ (ctx.existByRoleFiller.getD (r, f) #[]).toList)
    (hf : f ∈ srcLab) : k ∈ dstLab := by
  unfold checkExistFast at hchk
  dsimp only at hchk
  have hne : (ctx.existByRole.getD r #[]).isEmpty = false := by
    cases he : (ctx.existByRole.getD r #[]).isEmpty with
    | false => rfl
    | true => rw [Array.isEmpty_iff.mp he] at hfk; simp at hfk
  rw [hne, ite_eq_right (by decide)] at hchk
  by_cases hlt : srcLL.size < (ctx.existByRole.getD r #[]).size
  · rw [ite_eq_left hlt] at hchk
    have hfLL : f ∈ srcLL.toList := (hiff f).mpr hf
    exact Std.HashSet.contains_iff_mem.mp (array_all_sound (array_all_sound hchk f hfLL) k hfkF)
  · rw [ite_eq_right hlt] at hchk
    have h1 := array_all_sound hchk (f, k) hfk
    rw [Std.HashSet.contains_iff_mem.mpr hf, Bool.not_true, Bool.false_or] at h1
    exact Std.HashSet.contains_iff_mem.mp h1

private theorem contains_foldl_insert_nat_lm (arr : Array Nat)
    (init : Std.HashSet Nat) (x : Nat) :
    (arr.foldl (fun s p => s.insert p) init).contains x = true →
    init.contains x = true ∨ x ∈ arr.toList := by
  rw [← Array.foldl_toList]
  induction arr.toList generalizing init with
  | nil => intro h; exact Or.inl h
  | cons hd tl ih =>
    intro h
    simp only [List.foldl_cons] at h
    rcases ih (init.insert hd) h with h1 | h2
    · rw [Std.HashSet.contains_insert] at h1
      rcases Bool.or_eq_true_iff.mp h1 with hhd | hinit
      · have heq := beq_iff_eq.mp hhd
        subst heq
        exact Or.inr List.mem_cons_self
      · exact Or.inl hinit
    · exact Or.inr (List.mem_cons_of_mem _ h2)

theorem checkLabSubLL_sound {lab : Std.HashSet Nat} {ll : Array Nat}
    (h : checkLabSubLL lab ll = true) (j : Nat) (hj : j ∈ lab) : j ∈ ll.toList := by
  unfold checkLabSubLL at h
  by_cases hsz : ll.size ≤ 16
  · rw [ite_eq_left hsz] at h
    exact mem_of_contains_array (allHashSet_sound h j hj)
  · rw [ite_eq_right hsz] at h
    rcases contains_foldl_insert_nat_lm ll {} j (allHashSet_sound h j hj) with hnil | hmem
    · simp at hnil
    · exact hmem

theorem parAllHashMapIf_sound {κ ν : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    {usePar : Bool} {m : Std.HashMap κ ν} {f : κ → ν → Bool}
    (h : parAllHashMapIf usePar m f = true) :
    ∀ k v, m[k]? = some v → f k v = true := by
  unfold parAllHashMapIf at h
  cases usePar
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact allHashMap_sound h
  · simp only [↓reduceIte] at h
    exact parAllHashMap_sound h

end Sabrina.OWL2.SatGraph.Coupled
