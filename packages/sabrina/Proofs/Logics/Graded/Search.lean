import Sabrina.Logics.Graded.Search
import Proofs.Logics.Graded.Branch

/-! Proofs about `Sabrina.Logics.Graded.Search`. -/

namespace Sabrina.Graded

open ALC RoleChains

theorem checkClosed_sound {p : Problem} {maxNodes depth : Nat} {s : Branch}
    (h : checkClosed p maxNodes depth s = true) : ¬ s.Sat p := by
  induction depth generalizing s with
  | zero => cases h
  | succ n ih =>
    intro hs
    simp only [checkClosed] at h
    split at h
    · contradiction
    · rename_i t _
      obtain ⟨u,hu,hmodel⟩ := t.preserves hs
      exact ih (List.all_eq_true.mp h u hu) hmodel

theorem checkEvidence_sound {p : Problem} {maxNodes : Nat} {e : Evidence}
    (h : checkEvidence p maxNodes e = true) : evidenceClaim p e := by
  cases e with
  | model g => exact checkModel_sound h
  | refutation depth => exact fun hs => checkClosed_sound h (initial_sat hs)

theorem checkInclusion_sound {rules chains tbox q maxNodes e chars}
    (h : checkInclusion rules chains tbox q maxNodes e chars = true) :
    ((∀ r ∈ countedRoles tbox q, SimpleRoles.Simple rules chains (r,false)) ∧
     (∀ r ∈ chars.simpleRoles, SimpleRoles.Simple rules chains r)) ∧
      verdictClaim rules chains tbox q chars e.verdict := by
  rcases e with ⟨a,b⟩
  simp only [checkInclusion,Bool.and_eq_true] at h
  refine ⟨checkSimple_iff.mp h.1.1,?_⟩
  have ha := checkEvidence_sound h.1.2
  have hb := checkEvidence_sound h.2
  cases he : a.isModel <;> cases hf : b.isModel <;>
    simp only [evidenceClaim,he,hf,Bool.false_eq_true,↓reduceIte] at ha hb <;>
    simp only [InclusionEvidence.verdict,he,hf,verdictClaim]
  · intro ht
    obtain ⟨i,nom,hr,hc,hrc,hm,x,_⟩ := ht
    apply hb
    refine ⟨i,nom,hr,hc,hrc,?_,x,trivial⟩
    intro ax hax y hy
    rcases List.mem_cons.mp hax with heq | hax
    · subst ax
      apply Classical.byContradiction
      intro hneg
      exact ha ⟨i,nom,hr,hc,hrc,hm,y,hy,(holds_dual i nom y q.sup).mpr hneg⟩
    · exact hm ax hax y hy
  · obtain ⟨i,nom,hr,hc,hrc,hm,x,_⟩ := hb
    exact ⟨ha,⟨i,nom,hr,hc,hrc,fun ax hax => hm ax (List.mem_cons_of_mem _ hax),x,trivial⟩⟩
  · obtain ⟨i,nom,hr,hc,hrc,hm,x,_⟩ := ha
    exact ⟨hb,⟨i,nom,hr,hc,hrc,hm,x,trivial⟩⟩
  · exact ⟨ha,hb⟩

end Sabrina.Graded
