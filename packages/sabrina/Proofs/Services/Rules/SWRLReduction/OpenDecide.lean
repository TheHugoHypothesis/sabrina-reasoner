import Sabrina.Services.Rules.SWRLReduction.OpenDecide
import Proofs.Services.Rules.SWRLReduction.SymSearch
import Proofs.Services.Rules.SWRLReduction.RuledForm

/-! Proofs about `Sabrina.Services.Rules.SWRLReduction.OpenDecide`. -/

set_option autoImplicit false

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

theorem openDecideCore_sat {o : Ontology} {N : List IRI} {rules : List SWRLRule} {n b : Nat}
    {c : List Axiom} {m : SROIQDModel} (h : openDecideCore o N rules n b = .sat c m) :
    o.realFree = true ∧ rulesRealSafeBuiltins rules = true ∧ ModelWitness o N rules m := by
  unfold openDecideCore at h
  split at h
  · cases h
  rename_i hg
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hg
  have plain : ∀ {n}, openSearch (ontologyRanges o) o N rules b n true [[]] = .sat c m →
      o.realFree = true ∧ rulesRealSafeBuiltins rules = true ∧ ModelWitness o N rules m := by
    intro n h
    obtain ⟨-, defs, hlit, hbi, hs, hr⟩ := openSearch_sat _ _ _ h
    exact ⟨hg.1, hg.2, defs, hlit, hbi, fun ax hax => hs ax (List.mem_append_right _ hax), hr⟩
  split at h
  · split at h
    · exact plain h
    · exact symDecide_sat h
  · exact plain h

theorem openDecideCore_sat_sound {o : Ontology} {N : List IRI} {rules : List SWRLRule} {n b : Nat}
    {c : List Axiom} {m : SROIQDModel} (h : openDecideCore o N rules n b = .sat c m) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  obtain ⟨hrf, hsafe, defs, hlit, hbi, hs, hr⟩ := openDecideCore_sat h
  exact (satisfiableWithRules_real_iff_builtins N hrf hsafe).mp
    ⟨_, fun d l => Interpretation.individuals _ (.anonymous d l),
      by rw [Interpretation.withAnonymous_self']; exact hs,
      by rw [Interpretation.withAnonymous_self']; exact hr⟩

theorem openDecideCore_unsat_sound {o : Ontology} {N : List IRI} {rules : List SWRLRule} {n b : Nat}
    (h : openDecideCore o N rules n b = .unsat) :
    ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  unfold openDecideCore at h
  split at h
  · cases h
  have plain : ∀ {n}, openSearch (ontologyRanges o) o N rules b n true [[]] = .unsat →
      ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
    rintro n h ⟨i, assign, hs, hr⟩
    exact (openSearch_unsat _ _ _ h).2 (i.withAnonymous assign) hs hr []
      (List.mem_singleton_self _) (fun _ h => nomatch h)
  split at h
  · split at h
    · exact plain h
    · exact symDecide_unsat_sound h
  · exact plain h

theorem openDecide_sat {o : Ontology} {N : List IRI} {rules : List SWRLRule} {c : List Axiom}
    {m : SROIQDModel} (h : openDecide o N rules = .sat c m) :
    ∃ o' rules', unfoldRuled o rules = some (o', rules') ∧ openDecideCore o' N rules' = .sat c m := by
  unfold openDecide at h
  split at h
  · rename_i o' rules' hf; exact ⟨o', rules', (ruledForm_spec hf).1, h⟩
  · cases h

/-- **The case search is exact under the official semantics**: `sat`. -/
theorem openDecide_sat_sound {o : Ontology} {N : List IRI} {rules : List SWRLRule}
    {c : List Axiom} {m : SROIQDModel} (h : openDecide o N rules = .sat c m) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  obtain ⟨o', rules', hu, hd⟩ := openDecide_sat h
  exact (unfoldRuled_sat_iff hu).mpr (openDecideCore_sat_sound hd)

/-- **The case search is exact under the official semantics**: `unsat`. -/
theorem openDecide_unsat_sound {o : Ontology} {N : List IRI} {rules : List SWRLRule}
    (h : openDecide o N rules = .unsat) :
    ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  unfold openDecide at h
  split at h
  · rename_i hf
    exact fun hs => openDecideCore_unsat_sound h ((unfoldRuled_sat_iff (ruledForm_spec hf).1).mp hs)
  · cases h

theorem decideOpenRules_sound {o : Ontology} {N : List IRI} {rules : List SWRLRule} {b : Bool}
    {w : Option FastWitness} (hf : openForm o rules = true)
    (h : decideOpenRules? o N rules = .ok (some b, w)) :
    b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  obtain ⟨⟨o', rules'⟩, hf⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨hu, ho, hr⟩ := ruledForm_spec hf
  rw [unfoldRuled_sat_iff hu]
  simp only [decideOpenRules?, hf] at h
  split at h
  · rename_i hd
    split at hd
    · cases hd
    cases h
    simpa using openDecideCore_sat_sound hd
  · rename_i hd
    split at hd
    · cases hd
    cases h
    simpa using openDecideCore_unsat_sound hd
  · exact decideWithSWRLDataCegar_sound ho hr h

end Sabrina.OWL2.SWRL
