import Sabrina.Calculi.Tableau.SROIQD.OntologyQueries
import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction
import Sabrina.Semantics.OWL2.ClassHierarchy
import Sabrina.Calculi.Tableau.SROIQD.Termination.ForestFold
import Sabrina.Frontend.Preprocess.RoleAbsorption

/-! # Exact subsumption with countermodels

`exactSub? o a b` decides `o ⊨ a ⊑ b` for named classes. It first runs the bounded tableau on
the counter-problem `a ⊓ ¬b` and keeps its evidence only when `checkEvidence` accepts it; a
refutation proves the subsumption, a model refutes it and is returned. When the bounded search
gives no checked evidence, the exact SROIQ decision runs on the role-absorbed counter-problem
(absorption fires `D ⊓ ∃R.F ⊑ X` only where `F` holds), and outside its fragment the exact
decision with wider datatypes (`decideWithWiderDataRanges?`) decides.

A returned countermodel refutes more than the query: every pair `(c, d)` separated at one of its
worlds is a non-subsumption of `o` (`exactSub_harvest`). Classifiers use this to settle many
candidates per tableau run. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.OWL2
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.OWL2.Classification (decidesSubsumption decidesSubsumption_iff)

/-- Bounded tableau on the counter-problem of `a ⊑ b`, with checked evidence. -/
def counterEvidence? (o : Ontology) (a b : IRI) : Option (Bool × Option SROIQDModel) :=
  match normalizeWithDefs o with
  | none => none
  | some (defs, p) =>
    match queryToInclusions defs (.subClassOf (.named a) (.named b)) with
    | some [q] =>
      let cnt := counterProblem p q
      if q.sub.hasNoAnon && q.sup.hasNoAnon && cnt.checkSimple then
        let limits := Limits.forProblem cnt
        match propose cnt limits with
        | some ev =>
          if checkEvidence cnt limits.worlds ev then
            match ev with
            | .model m => some (false, some m)
            | .refutation _ _ => some (true, none)
          else none
        | none => none
      else none
    | _ => none

/-- The counter-problem of a normalized query is satisfiable exactly when the query fails. -/
theorem entails_iff_not_counter_sat {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    {a b : IRI} {q : Inclusion}
    (hnorm : normalizeWithDefs o = some (defs, p))
    (hq : queryToInclusions defs (.subClassOf (.named a) (.named b)) = some [q])
    (hsub : q.sub.hasNoAnon = true) (hsup : q.sup.hasNoAnon = true) :
    Entails datatypeMap o [.subClassOf (.named a) (.named b)] ↔ ¬ (counterProblem p q).Sat := by
  have hnoAnon : ∀ q' ∈ [q], q'.sub.hasNoAnon = true ∧ q'.sup.hasNoAnon = true := by
    intro q' hq'; rw [List.mem_singleton.mp hq']; exact ⟨hsub, hsup⟩
  rw [(query_entails_iff_inclusions hnorm hq hnoAnon).1, ← entails_subClass_iff p q hsub hsup]
  simp

theorem counterEvidence_iff {o : Ontology} {a b : IRI} {t : Bool} {m? : Option SROIQDModel}
    (h : counterEvidence? o a b = some (t, m?)) :
    t = true ↔ Entails datatypeMap o [.subClassOf (.named a) (.named b)] := by
  unfold counterEvidence? at h
  split at h
  · cases h
  · rename_i defs p hnorm
    split at h
    · rename_i q hq
      dsimp only at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨hsub, hsup⟩, _⟩ := hcond
        rw [entails_iff_not_counter_sat hnorm hq hsub hsup]
        split at h
        · rename_i ev _
          split at h
          · rename_i hchk
            have hclaim := checkEvidence_sound hchk
            cases ev with
            | model m =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp only [evidenceClaim, Evidence.isModel, ↓reduceIte] at hclaim
              simp [hclaim]
            | refutation d _ =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp only [evidenceClaim, Evidence.isModel, Bool.false_eq_true, ↓reduceIte] at hclaim
              simp [hclaim]
          · cases h
        · cases h
      · cases h
    · cases h

/-- Exact SROIQ decision on the counter-problem of the role-absorbed ontology. -/
def absorbedExact? (o : Ontology) (a b : IRI) : Option Bool :=
  if RoleAbsorption.usesAbsorbPrefix a || RoleAbsorption.usesAbsorbPrefix b then none
  else
    match normalizeWithDefs (RoleAbsorption.absorbOntology o) with
    | none => none
    | some (defs, p) =>
      match queryToInclusions defs (.subClassOf (.named a) (.named b)) with
      | some [q] =>
        if q.sub.hasNoAnon && q.sup.hasNoAnon then
          (Termination.decideSROIQDWithCandidate? (counterProblem p q)).map fun r => !r.1
        else none
      | _ => none

theorem absorbedExact_iff {o : Ontology} {a b : IRI} {t : Bool} (h : absorbedExact? o a b = some t) :
    t = true ↔ Entails datatypeMap o [.subClassOf (.named a) (.named b)] := by
  unfold absorbedExact? at h
  split at h
  · cases h
  · rename_i hpre
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hpre
    rw [← RoleAbsorption.absorbOntology_entails_subClass_iff hpre.1 hpre.2]
    split at h
    · cases h
    · rename_i defs p hnorm
      split at h
      · rename_i q hq
        split at h
        · rename_i hno
          simp only [Bool.and_eq_true] at hno
          rw [entails_iff_not_counter_sat hnorm hq hno.1 hno.2]
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨ans, m?⟩, hdec, rfl⟩ := h
          have := Termination.decideSROIQDWithCandidate_iff hdec
          cases ans <;> simp_all
        · cases h
      · cases h

/-- Decide `o ⊨ a ⊑ b`, returning a checked countermodel when the bounded tableau finds one. -/
def exactSub? (o : Ontology) (a b : IRI) : Option (Bool × Option SROIQDModel) :=
  match counterEvidence? o a b with
  | some r => some r
  | none =>
    match absorbedExact? o a b with
    | some t => some (t, none)
    | none => (decidesSubsumption Termination.WiderData.decideWithWiderDataRanges? o a b).map (·, none)

theorem exactSub_iff {o : Ontology} {a b : IRI} {t : Bool} {m? : Option SROIQDModel}
    (h : exactSub? o a b = some (t, m?)) :
    t = true ↔ Entails datatypeMap o [.subClassOf (.named a) (.named b)] := by
  unfold exactSub? at h
  split at h
  · rename_i r hr
    cases h
    exact counterEvidence_iff hr
  · split at h
    · rename_i t' ht
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact absorbedExact_iff ht
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨t', hdec, rfl, -⟩ := h
      exact decidesSubsumption_iff Termination.WiderData.decideWithWiderDataRanges_iff hdec

/-- A returned countermodel is checked against a root-changed copy of the normalized ontology. -/
theorem exactSub_model {o : Ontology} {a b : IRI} {t : Bool} {m : SROIQDModel}
    (h : exactSub? o a b = some (t, some m)) :
    ∃ defs p r, normalizeWithDefs o = some (defs, p) ∧
      checkModel ({ p with root := r } : Problem) m = true := by
  unfold exactSub? at h
  split at h
  · rename_i r hr
    cases h
    unfold counterEvidence? at hr
    split at hr
    · cases hr
    · rename_i defs p hnorm
      split at hr
      · rename_i q _
        dsimp only at hr
        split at hr
        · split at hr
          · rename_i ev _
            split at hr
            · rename_i hchk
              cases ev with
              | model m' =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hr
                obtain ⟨-, hm⟩ := hr
                cases hm
                exact ⟨defs, p, .conj q.sub q.sup.dual, hnorm, hchk⟩
              | refutation _ _ => simp at hr
            · cases hr
          · cases hr
        · cases hr
      · cases hr
  · split at h <;> simp at h

/-- Some world of `m` holds `c` and not `d`. -/
def separatedAt (m : SROIQDModel) (c d : IRI) : Bool :=
  m.graph.worlds.any fun w => eval? m w (.conj (.atom c) (Concept.atom d).dual) == some true

/-- Every pair separated in a countermodel returned by `exactSub?` is a non-subsumption. -/
theorem exactSub_harvest {o : Ontology} {a b c d : IRI} {t : Bool} {m : SROIQDModel}
    (h : exactSub? o a b = some (t, some m)) (hsep : separatedAt m c d = true)
    (hcT : c ≠ thing) (hcN : c ≠ nothing) (hdT : d ≠ thing) (hdN : d ≠ nothing) :
    ¬ Entails datatypeMap o [.subClassOf (.named c) (.named d)] := by
  obtain ⟨defs, p, r, hnorm, hchk⟩ := exactSub_model h
  have hsat : (counterProblem p ⟨.atom c, .atom d⟩).Sat := by
    have hc : checkModel (counterProblem p ⟨.atom c, .atom d⟩) m = true := by
      unfold checkModel at hchk ⊢
      simp only [Bool.and_eq_true] at hchk ⊢
      exact ⟨hchk.1, hsep⟩
    exact checkModel_sound hc
  have hq : queryToInclusions defs (.subClassOf (.named c) (.named d)) =
      some [⟨.atom c, .atom d⟩] := by
    simp [queryToInclusions, unfoldAxiom, unfoldClassExpr, rawQueryToInclusions,
      normClassExpr, beq_false_of_ne hcT, beq_false_of_ne hcN, beq_false_of_ne hdT, beq_false_of_ne hdN]
  rw [entails_iff_not_counter_sat hnorm hq rfl rfl]
  exact fun hn => hn hsat

/-- Bounded tableau consistency check of `o` with checked evidence. -/
def boundedSat? (o : Ontology) : Option Bool :=
  match normalizeWithDefs o with
  | none => none
  | some (_, p) =>
    match propose p (Limits.forProblem p) with
    | some ev => if checkConsistency p (Limits.forProblem p).worlds ev then some ev.isModel else none
    | none => none

theorem boundedSat_iff {o : Ontology} {b : Bool} (h : boundedSat? o = some b) :
    b = true ↔ Satisfiable datatypeMap o := by
  unfold boundedSat? at h
  split at h
  · cases h
  · rename_i defs p hnorm
    split at h
    · rename_i ev _
      split at h
      · rename_i hchk
        cases h
        have hclaim := (checkOntologyConsistency_sound hnorm hchk).2
        cases hm : ev.isModel <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hclaim ⊢
        · exact ⟨fun h => h.elim, fun hs => hclaim hs⟩
        · exact ⟨fun _ => hclaim, fun _ => trivial⟩
      · cases h
    · cases h

/-- Decide satisfiability of `o`: bounded tableau with checked evidence, then the exact procedure. -/
def exactSat? (o : Ontology) : Option Bool :=
  match boundedSat? o with
  | some b => some b
  | none => Termination.WiderData.decideWithWiderDataRanges? o

theorem exactSat_iff {o : Ontology} {b : Bool} (h : exactSat? o = some b) :
    b = true ↔ Satisfiable datatypeMap o := by
  unfold exactSat? at h
  split at h
  · rename_i b' hb
    cases h
    exact boundedSat_iff hb
  · exact Termination.WiderData.decideWithWiderDataRanges_iff h

end Sabrina.OWL2.SROIQD
