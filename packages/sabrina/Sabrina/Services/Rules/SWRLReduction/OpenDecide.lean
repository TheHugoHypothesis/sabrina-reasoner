import Sabrina.Services.Rules.SWRLReduction.SymSearch

/-!
# Deciding an ontology with rules over open values

`openDecide` joins the two case searches: `openSearch` splits on the instances of the rules over
asserted values, `symDecide` gives names to the values nobody asserted. Both answers are proved for
the official semantics.
-/

set_option autoImplicit false

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

/-- Steps of the plain search before the values that nobody asserted get names. Splitting on the
    instances of the rules is enough for most ontologies. -/
def plainSteps : Nat := 64

/-- Steps of the search over named values. Rules that keep generating values have no bound that
    decides them: they can encode a counter machine. -/
def namedSteps : Nat := 512

/-- Decide `o` with DL-safe `rules`: the case search over instances, for a few steps, then the one
    over named values, then the first one for all its `steps`. -/
def openDecide (o : Ontology) (N : List IRI) (rules : List SWRLRule) (steps : Nat := 4096)
    (maxBatch : Nat := 4096) : OpenResult :=
  if !(o.realFree && rulesRealSafeBuiltins rules) then .unknown
  else match openSearch (ontologyRanges o) o N rules maxBatch (min steps plainSteps) true [[]] with
    | .unknown => match symDecide o N rules (min steps namedSteps) maxBatch with
      | .unknown => openSearch (ontologyRanges o) o N rules maxBatch steps true [[]]
      | r => r
    | r => r

theorem openDecide_sat {o : Ontology} {N : List IRI} {rules : List SWRLRule} {n b : Nat}
    {c : List Axiom} {m : SROIQDModel} (h : openDecide o N rules n b = .sat c m) :
    o.realFree = true ∧ rulesRealSafeBuiltins rules = true ∧ ModelWitness o N rules m := by
  unfold openDecide at h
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

/-- **The case search is exact under the official semantics**: `sat`. -/
theorem openDecide_sat_sound {o : Ontology} {N : List IRI} {rules : List SWRLRule} {n b : Nat}
    {c : List Axiom} {m : SROIQDModel} (h : openDecide o N rules n b = .sat c m) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  obtain ⟨hrf, hsafe, defs, hlit, hbi, hs, hr⟩ := openDecide_sat h
  exact (satisfiableWithRules_real_iff_builtins N hrf hsafe).mp
    ⟨_, fun d l => Interpretation.individuals _ (.anonymous d l),
      by rw [Interpretation.withAnonymous_self']; exact hs,
      by rw [Interpretation.withAnonymous_self']; exact hr⟩

/-- **The case search is exact under the official semantics**: `unsat`. -/
theorem openDecide_unsat_sound {o : Ontology} {N : List IRI} {rules : List SWRLRule} {n b : Nat}
    (h : openDecide o N rules n b = .unsat) :
    ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  unfold openDecide at h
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

/-- Decide `o` with DL-safe `rules` where rules may read data values that are not asserted: the
    case search, then the CEGAR check that encodes violated instances. -/
def decideOpenRules? (o : Ontology) (N : List IRI) (rules : List SWRLRule) :
    Except String (Option Bool × Option FastWitness) :=
  match (if rules.isEmpty then .unknown else openDecide o N rules) with
  | .sat _ _ => .ok (some true, none)
  | .unsat => .ok (some false, none)
  | .unknown => decideWithSWRLDataCegar? o N rules

theorem decideOpenRules_sound {o : Ontology} {N : List IRI} {rules : List SWRLRule} {b : Bool}
    {w : Option FastWitness} (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true)
    (h : decideOpenRules? o N rules = .ok (some b, w)) :
    b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  unfold decideOpenRules? at h
  split at h
  · rename_i hd
    split at hd
    · cases hd
    cases h
    simpa using openDecide_sat_sound hd
  · rename_i hd
    split at hd
    · cases hd
    cases h
    simpa using openDecide_unsat_sound hd
  · exact decideWithSWRLDataCegar_sound ho hr h

end Sabrina.OWL2.SWRL
