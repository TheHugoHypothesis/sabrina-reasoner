import Sabrina.Kernel.SaturationCompleteness.CertifyLabels
import Proofs.Kernel.SaturationCompleteness.CertifyCore

/-! Proofs about `Sabrina.Kernel.SaturationCompleteness.CertifyLabels`. -/

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

theorem certLabelsChainMaxVisOk_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {auto? : Option RoleAuto} {nomTbl : NomCanonTable}
    {visMap : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))}
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (h : certLabelsChainMaxVisOk c.index st crit auto? nomTbl visMap = true) :
    ∀ auto, auto? = some auto → ChainAllVisSound c st crit auto visMap := by
  intro auto hautoEq ρ' g vis hvisGet u q huqS
  unfold certLabelsChainMaxVisOk at h
  rw [hautoEq] at h; dsimp only at h
  have htbl := hnomTbl auto hautoEq
  have hcan := (checkNomCanonTable_sound c htbl).1
  have hEntry := parAllHashSet_sound (parAllHashMap_sound h (ρ', g) vis hvisGet) (u, q) huqS
  simp only [Bool.and_eq_true] at hEntry
  refine ⟨?_, ?_⟩
  · intro hnull
    have h1 := hEntry.1
    rw [hnull] at h1; simp only [Bool.not_true, Bool.false_or] at h1
    exact Std.HashSet.contains_iff_mem.mp h1
  · intro a u' hu'Act hu'Can hcgs q' hstq
    have h1 := allCanonGraphSteps_sound c htbl hEntry.2 hcgs
    rw [isActive_iff.mpr hu'Act, hcan u' hu'Act, hu'Can, beq_self_eq_true,
      Bool.and_self, Bool.not_true, Bool.false_or, hstq] at h1
    exact Std.HashSet.contains_iff_mem.mp h1

theorem certLabelsBasicD_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat}
    {dualArr : Array (Option Nat)}
    (hdual : ∀ k, k < c.table.concepts.size → dualArr.getD k none = c.table.lookup (c.concept k).dual)
    (haff : checkAffSetClosed c c.index affSet = true)
    (hlb : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLabelsBasicD c c.index st crit affSet dualArr = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, c.concept j ≠ .bottom) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ k ∈ st.labels.getD v {},
      c.concept k ≠ (c.concept j).dual) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ l r,
      c.table.nodes.getD j .top = .conj l r → l ∈ st.labels.getD v {} ∧ r ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ l r,
      c.table.nodes.getD j .top = .disj l r →
      labeledAlternative c.table (st.labels.getD v {}) c.table.nodes.size l = true ∨
      labeledAlternative c.table (st.labels.getD v {}) c.table.nodes.size r = true) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ f,
      c.table.nodes.getD j .top = .some ρ f →
      (ρ ∈ st.loops.getD v {} ∧ f ∈ st.labels.getD v {}) ∨
      (∃ e ∈ (st.out.getD v #[]).toList,
        ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∨
      PredSome c st crit v ρ f) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ n ρ f,
      c.table.nodes.getD j .top = .min n ρ f → n ≥ 1 →
      MinOld c st crit v n ρ f ∨ PredMin c st crit v n ρ f) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g → ρ' ∈ st.loops.getD v {} → g ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g →
      ∀ e ∈ (st.out.getD v #[]).toList,
        ρ' ∈ (c.index.superRoles.getD e.role #[]).toList →
        labeledAlternative c.table (st.labels.getD e.target {}) c.table.nodes.size g = true) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g →
      ∀ ρ u, (ρ, u) ∈ (st.inn.getD v #[]).toList →
        ρ' ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).toList → g ∈ st.labels.getD u {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ r,
      c.table.nodes.getD j .top = .atom (.self r true) →
      ∀ ρ, c.table.lookupRole r = some ρ → ρ ∈ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ r,
      c.table.nodes.getD j .top = .atom (.self r false) →
      ¬ AffectedRole p r ∧ ∀ ρ, c.table.lookupRole r = some ρ → ρ ∉ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ c',
      c.table.nodes.getD j .top = .atom c' →
      match c' with
      | .self .. | .nom .. | .dataSome .. | .dataAll ..
      | .dataValue .. | .dataMin .. | .dataMax .. => True
      | _ => False) := by
  unfold certLabelsBasicD at h
  dsimp only at h
  have hjEntry : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, _ := fun v hv j hj => by
    have h1 := parAllRangeC_sound h v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := array_all_sound h1 j ((hll v hv j).mpr hj)
    simp only [Bool.and_eq_true] at h2
    exact h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv j hj hbot
    have h1 := (hjEntry v hv j hj).1.1
    rw [hbot] at h1; cases h1
  · intro v hv j hj k hk hdualEq
    have h1 := (hjEntry v hv j hj).1.2
    have hjlt := hlb v hv j hj
    have hklt := hlb v hv k hk
    have hlk : c.table.lookup (c.concept j).dual = some k := by
      have hlc := hcore.canon.lookupComplete k hklt
      have hck : c.table.concepts[k]'hklt = c.concept k := by
        simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hklt]
      rw [hck, hdualEq] at hlc
      exact hlc
    rw [hdual j hjlt, hlk] at h1; dsimp only at h1
    rw [Std.HashSet.contains_iff_mem.mpr hk] at h1; cases h1
  · intro v hv j hj l r hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h1
    exact ⟨Std.HashSet.contains_iff_mem.mp hl, Std.HashSet.contains_iff_mem.mp hr⟩
  · intro v hv j hj l r hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    exact Bool.or_eq_true_iff.mp h1
  · intro v hv j hj ρ f hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    rcases Bool.or_eq_true_iff.mp h1 with hold | hpred
    · exact (someOldB_sound hold).elim .inl (fun h => .inr (.inl h))
    · exact .inr (.inr (predSomeB_sound (hll v hv) hpred))
  · intro v hv j hj cnt ρ f hnd hge
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    have hnz : (cnt == 0) = false := beq_false_of_ne (by omega)
    rw [ite_eq_right (by rw [hnz]; decide)] at h1
    rcases Bool.or_eq_true_iff.mp h1 with hold | hpred
    · rcases Bool.or_eq_true_iff.mp hold with hold | hnom
      · exact .inl (minOldB_sound hll hactOut hv hold)
      · exact .inl (minOldNomB_sound hll hactOut hv hnom)
    · exact .inr (predMinB_sound hll hactOut hv hpred)
  · intro v hv j hj ρ' g hnd hlo
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.1.1
    rw [Std.HashSet.contains_iff_mem.mpr hlo] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact Std.HashSet.contains_iff_mem.mp h2
  · intro v hv j hj ρ' g hnd e he hsup
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := array_all_sound h1.1.2 e he
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
    rw [hc] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact h2
  · intro v hv j hj ρ' g hnd ρ u hin hsup
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := array_all_sound h1.2 (ρ, u) hin
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
    rw [hc] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact Std.HashSet.contains_iff_mem.mp h2
  · intro v hv j hj r hnd ρ hlk
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    rw [hlk] at h1; dsimp only at h1
    exact Std.HashSet.contains_iff_mem.mp h1
  · intro v hv j hj r hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    cases hlk : c.table.lookupRole r with
    | none => rw [hlk] at h1; cases h1
    | some ρ₀ =>
      rw [hlk] at h1; dsimp only at h1
      obtain ⟨hnaff, hnlo⟩ := Bool.and_eq_true_iff.mp h1
      have hspec := Table.lookupRole_spec hlk
      have hlt : ρ₀ < c.table.roles.size := Table.lt_of_getElem? hspec
      have heq : c.role ρ₀ = r := c.role_eq_of_getElem? hspec
      refine ⟨heq ▸ not_affected_of_not_mem_affSet c hcore haff hlt (by simpa using hnaff),
        fun ρ hlk' hmem => ?_⟩
      have hEq : ρ = ρ₀ := (Option.some.inj hlk').symm
      subst hEq
      rw [Std.HashSet.contains_iff_mem.mpr hmem] at hnlo; cases hnlo
  · intro v hv j hj c' hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1
    cases c' <;> first | trivial | cases h1

theorem certLabelsBasic_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat}
    (haff : checkAffSetClosed c c.index affSet = true)
    (hlb : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLabelsBasic c c.index st crit affSet = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, c.concept j ≠ .bottom) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ k ∈ st.labels.getD v {},
      c.concept k ≠ (c.concept j).dual) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ l r,
      c.table.nodes.getD j .top = .conj l r → l ∈ st.labels.getD v {} ∧ r ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ l r,
      c.table.nodes.getD j .top = .disj l r →
      labeledAlternative c.table (st.labels.getD v {}) c.table.nodes.size l = true ∨
      labeledAlternative c.table (st.labels.getD v {}) c.table.nodes.size r = true) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ f,
      c.table.nodes.getD j .top = .some ρ f →
      (ρ ∈ st.loops.getD v {} ∧ f ∈ st.labels.getD v {}) ∨
      (∃ e ∈ (st.out.getD v #[]).toList,
        ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∨
      PredSome c st crit v ρ f) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ n ρ f,
      c.table.nodes.getD j .top = .min n ρ f → n ≥ 1 →
      MinOld c st crit v n ρ f ∨ PredMin c st crit v n ρ f) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g → ρ' ∈ st.loops.getD v {} → g ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g →
      ∀ e ∈ (st.out.getD v #[]).toList,
        ρ' ∈ (c.index.superRoles.getD e.role #[]).toList →
        labeledAlternative c.table (st.labels.getD e.target {}) c.table.nodes.size g = true) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g →
      ∀ ρ u, (ρ, u) ∈ (st.inn.getD v #[]).toList →
        ρ' ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).toList → g ∈ st.labels.getD u {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ r,
      c.table.nodes.getD j .top = .atom (.self r true) →
      ∀ ρ, c.table.lookupRole r = some ρ → ρ ∈ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ r,
      c.table.nodes.getD j .top = .atom (.self r false) →
      ¬ AffectedRole p r ∧ ∀ ρ, c.table.lookupRole r = some ρ → ρ ∉ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ c',
      c.table.nodes.getD j .top = .atom c' →
      match c' with
      | .self .. | .nom .. | .dataSome .. | .dataAll ..
      | .dataValue .. | .dataMin .. | .dataMax .. => True
      | _ => False) :=
  certLabelsBasicD_sound c hcore (fun k hk => by
    simp [Array.getD_eq_getD_getElem?, hk]) haff hlb hll hactOut h

theorem certLabelsChainMaxNodesD_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat} {auto? : Option RoleAuto}
    {nomTbl : NomCanonTable}
    {visMap : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))}
    {dualArr : Array (Option Nat)}
    (hdual : ∀ d, dualArr.getD d none = c.table.lookup (c.concept d).dual ∨ dualArr.getD d none = none)
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : ∀ a, auto? = some a → RoleAutoCert c a)
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (hvisSound : ∀ a, auto? = some a → ChainAllVisSound c st crit a visMap)
    (hlb : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLabelsChainMaxNodesD c c.index st crit affSet auto? nomTbl visMap dualArr = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g → AffectedRole p (c.role ρ') →
      (st.out.getD v #[] = #[] ∧ st.inn.getD v #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD v {}) ∨
      (∃ auto, RoleAutoCert c auto ∧ AutoAllClosed c st crit auto v ρ' g) ∨
      (¬ hasPosNom c st v ∧ NonComposedChains p ∧
       ∀ ch ∈ p.chains, ∀ b : Bool,
         RoleSubStar p (ch.head, b) (c.role ρ') →
         let word := if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body
         ∀ r₁ r₂ rest, word = r₁ :: r₂ :: rest →
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ →
              RoleSubStar p (c.role ρ₁) r₁ → ¬ hasPosNom c st u₁) ∧
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ → RoleSubStar p (c.role ρ₁) r₁ →
            ∀ fwd₂ ρ₂ u₂, GraphStep c st u₁ fwd₂ ρ₂ u₂ → RoleSubStar p (c.role ρ₂) r₂ →
              ch.body ≠ [(ch.head, false), (ch.head, false)] ∧
              rest = [] ∧ fwd₁ = false ∧ fwd₂ = false ∧ g ∈ st.labels.getD u₂ {}))) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → ¬ AffectedRole p (c.role s)) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → mergeCandidates c c.index st v s d ≤ m) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → s ∈ st.loops.getD v {} →
      d ∈ st.labels.getD v {} ∨ ∃ nd ∈ st.labels.getD v {}, c.concept nd = (c.concept d).dual) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d →
      ∀ e ∈ (st.out.getD v #[]).toList, s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∈ st.labels.getD e.target {} ∨
        ∃ nd ∈ st.labels.getD e.target {}, c.concept nd = (c.concept d).dual) ∧
    (∀ u, ActiveNode st crit u → ∀ e ∈ (st.out.getD u #[]).toList,
      ¬ hasPosNom c st e.target →
      ∀ j ∈ st.labels.getD e.target {}, ∀ m s d,
        c.table.nodes.getD j .top = .max m s d →
        mergeCandidates c c.index st e.target s d = m →
        c.index.inverse.getD s s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∉ st.labels.getD u {} ∧ ∃ nd ∈ st.labels.getD u {}, c.concept nd = (c.concept d).dual) := by
  unfold certLabelsChainMaxNodesD at h
  dsimp only at h
  have hvBoth : ∀ v, ActiveNode st crit v → _ := fun v hv => by
    have h1 := parAllRangeC_sound h v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    exact h1
  have hdecSound : ∀ {w d : Nat},
      ((st.labels.getD w {}).contains d ||
        match dualArr.getD d none with
        | some nd => (st.labels.getD w {}).contains nd
        | none => false) = true →
      d ∈ st.labels.getD w {} ∨ ∃ nd ∈ st.labels.getD w {}, c.concept nd = (c.concept d).dual := by
    intro w d hd
    rcases Bool.or_eq_true_iff.mp hd with h1 | h2
    · exact .inl (Std.HashSet.contains_iff_mem.mp h1)
    · cases hlk : dualArr.getD d none with
      | none => rw [hlk] at h2; cases h2
      | some nd =>
        rw [hlk] at h2; dsimp only at h2
        have hlk' : c.table.lookup (c.concept d).dual = some nd := by
          rcases hdual d with heq | hnone
          · exact heq.symm.trans hlk
          · rw [hnone] at hlk; cases hlk
        exact .inr ⟨nd, Std.HashSet.contains_iff_mem.mp h2, c.concept_eq_of_getElem? (Table.lookup_spec hlk')⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- allChainClosed
    intro v hv j hj ρ' g hnd haffR
    have hjlt := hlb v hv j hj
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    have hget : c.table.nodes[j]? = some (.all ρ' g) := by
      have h1 := Array.getElem?_eq_getElem hjN
      have h2 : c.table.nodes.getD j .top = c.table.nodes[j] := by simp [Array.getD_eq_getD_getElem?, h1]
      exact h1.trans (congrArg some (h2.symm.trans hnd))
    unfold Table.NodeOK at hok
    rw [hget] at hok
    cases hcj : c.table.concepts[j]? with
    | none => rw [hcj] at hok; exact absurd hok id
    | some cpt =>
      rw [hcj] at hok
      obtain ⟨_, rr, _, hrrGet, _, _⟩ := hok
      have hρ'lt : ρ' < c.table.roles.size := Table.lt_of_getElem? hrrGet
      have hρ'Aff : affSet.contains ρ' = true :=
        Std.HashSet.contains_iff_mem.mpr (mem_affSet_of_affected c hcore haff hρ'lt haffR)
      have h2 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
      rw [hnd] at h2; dsimp only at h2
      rw [hρ'Aff] at h2; simp only [Bool.not_true, Bool.false_or] at h2
      rcases Bool.or_eq_true_iff.mp h2 with hemp | hrest
      · simp only [Bool.and_eq_true] at hemp
        exact .inl ⟨Array.isEmpty_iff.mp hemp.1.1, Array.isEmpty_iff.mp hemp.1.2,
          not_mem_of_hashSet_isEmpty hemp.2⟩
      · cases hautoEq : auto? with
        | some auto =>
          have htbl := hnomTbl auto hautoEq
          have hcan := (checkNomCanonTable_sound c htbl).1
          rw [hautoEq] at hrest
          dsimp only at hrest
          simp only [Bool.and_eq_true] at hrest
          obtain ⟨hnull0, hstep0⟩ := hrest
          let vis := visMap.getD (ρ', g) {}
          have hvisMem : ∀ u q, (u, q) ∈ vis →
              (auto.nullable.getD q false = true → g ∈ st.labels.getD u {}) ∧
              (∀ a u', ActiveNode st crit u' → canonNom c st crit u' = u' →
                CanonGraphStep c st crit u a u' →
                ∀ q', (auto.step.getD q {})[a]? = some q' → (u', q') ∈ vis) := by
            intro u q huq
            obtain ⟨visS, hvisGet, huqS⟩ := mem_getD_hashMap_hashSet huq
            have hvisEq : vis = visS := by
              change visMap.getD (ρ', g) {} = visS
              rw [Std.HashMap.getD_eq_getD_getElem?, hvisGet]; rfl
            have hS := hvisSound auto hautoEq ρ' g visS hvisGet u q huqS
            exact ⟨hS.1, fun a u' ha hc hstep q' hstq => hvisEq ▸ hS.2 a u' ha hc hstep q' hstq⟩
          have hcvEq : nomTbl.canonArr.getD v v = canonNom c st crit v := hcan v hv
          rw [hcvEq] at hnull0 hstep0
          refine .inr (.inl ⟨auto, hauto auto hautoEq,
            fun u q => (u = canonNom c st crit v ∧ q = auto.init.getD ρ' 0) ∨ (u, q) ∈ vis,
            .inl ⟨rfl, rfl⟩, ?_, ?_⟩)
          · intro u q hR hnull
            rcases hR with ⟨rfl, rfl⟩ | huq
            · rw [hnull] at hnull0; simp only [Bool.not_true, Bool.false_or] at hnull0
              exact Std.HashSet.contains_iff_mem.mp hnull0
            · exact (hvisMem u q huq).1 hnull
          · intro u q hR a u' hu'Act hu'Can hcgs q' hstq
            rcases hR with ⟨rfl, rfl⟩ | huq
            · have h1 := allCanonGraphSteps_sound c htbl hstep0 hcgs
              rw [isActive_iff.mpr hu'Act, hcan u' hu'Act, hu'Can, beq_self_eq_true,
                Bool.and_self, Bool.not_true, Bool.false_or, hstq] at h1
              exact .inr (Std.HashSet.contains_iff_mem.mp h1)
            · exact .inr ((hvisMem u q huq).2 a u' hu'Act hu'Can hcgs q' hstq)
        | none =>
          rw [hautoEq] at hrest
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest
          obtain ⟨⟨hnoNomV, hnc⟩, hchk⟩ := hrest
          refine .inr (.inr ⟨(fun hnom => by
            have hb := (hasPosNomArr_iff c (hll v hv)).mpr hnom
            rw [hb] at hnoNomV; cases hnoNomV),
            checkNonComposedChains_sound c hcore haff hnc, ?_⟩)
          intro ch hch b hsub word r₁ r₂ rest hword
          have hch1 := List.all_eq_true.mp hchk ch hch
          have hb1 := List.all_eq_true.mp hch1 b (by cases b <;> simp)
          cases hlk : c.table.lookupRole (ch.head, false) with
          | none => rw [hlk] at hb1; simp at hb1
          | some hid =>
            rw [hlk] at hb1; dsimp only at hb1
            have hspec := Table.lookupRole_spec hlk
            have hlt : hid < c.table.roles.size := Table.lt_of_getElem? hspec
            have heq : c.role hid = (ch.head, false) := c.role_eq_of_getElem? hspec
            have hhb : (if b then c.index.inverse.getD hid hid else hid) < c.table.roles.size ∧
                c.role (if b then c.index.inverse.getD hid hid else hid) = (ch.head, b) := by
              cases b with
              | false => exact ⟨hlt, heq⟩
              | true =>
                have hinv := c.index_inverse_sound hlt
                have h2' := hinv.2
                change c.role (c.index.inverse.getD hid hid) = flipRole (c.role hid) at h2'
                exact ⟨hinv.1, by simp only [↓reduceIte]; rw [h2', heq]; rfl⟩
            have hsupB := superRoles_of_roleSubStar c hcore.canon hhb.1 hρ'lt (by rw [hhb.2]; exact hsub)
            have hsupC : (c.index.superRoles.getD (if b then c.index.inverse.getD hid hid else hid) #[]).contains ρ' = true :=
              Array.contains_iff_mem.mpr (Array.mem_def.mpr hsupB)
            simp only [hsupC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb1
            dsimp only [word] at hword
            rw [hword] at hb1; dsimp only at hb1
            cases hlk1 : c.table.lookupRole r₁ with
            | none => rw [hlk1] at hb1; simp at hb1
            | some id₁ =>
              cases hlk2 : c.table.lookupRole r₂ with
              | none => rw [hlk1, hlk2] at hb1; simp at hb1
              | some id₂ =>
                rw [hlk1, hlk2] at hb1; dsimp only at hb1
                have hspec1 := Table.lookupRole_spec hlk1
                have hlt1 : id₁ < c.table.roles.size := Table.lt_of_getElem? hspec1
                have heq1 : c.role id₁ = r₁ := c.role_eq_of_getElem? hspec1
                have hspec2 := Table.lookupRole_spec hlk2
                have hlt2 : id₂ < c.table.roles.size := Table.lt_of_getElem? hspec2
                have heq2 : c.role id₂ = r₂ := c.role_eq_of_getElem? hspec2
                have hstep1Ok : ∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ → RoleSubStar p (c.role ρ₁) r₁ →
                    noPosNomHashSet c st u₁ = true ∧
                    allGraphSteps c c.index st u₁ (fun fwd₂ ρ₂ u₂ =>
                      !(c.index.superRoles.getD ρ₂ #[]).contains id₂ ||
                      (!(ch.body == [(ch.head, false), (ch.head, false)]) && rest.isEmpty &&
                       !fwd₁ && !fwd₂ && (st.labels.getD u₂ {}).contains g)) = true := by
                  intro fwd₁ ρ₁ u₁ hst1 hsub1
                  obtain ⟨hρ₁lt, hf1⟩ := allGraphSteps_sound c hb1 hst1
                  have hsup1 := superRoles_of_roleSubStar c hcore.canon hρ₁lt hlt1 (by rw [heq1]; exact hsub1)
                  have hc1 := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup1)
                  rw [hc1] at hf1; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hf1
                  exact hf1
                refine ⟨fun fwd₁ ρ₁ u₁ hst1 hsub1 => noPosNomHashSet_sound c (hstep1Ok fwd₁ ρ₁ u₁ hst1 hsub1).1,
                  fun fwd₁ ρ₁ u₁ hst1 hsub1 fwd₂ ρ₂ u₂ hst2 hsub2 => ?_⟩
                obtain ⟨hρ₂lt, hf2⟩ := allGraphSteps_sound c (hstep1Ok fwd₁ ρ₁ u₁ hst1 hsub1).2 hst2
                have hsup2 := superRoles_of_roleSubStar c hcore.canon hρ₂lt hlt2 (by rw [heq2]; exact hsub2)
                have hc2 := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup2)
                rw [hc2] at hf2
                simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hf2
                exact ⟨fun heq => by rw [heq] at hf2; simp at hf2,
                  List.isEmpty_iff.mp hf2.1.1.1.2, hf2.1.1.2, hf2.1.2,
                  Std.HashSet.contains_iff_mem.mp hf2.2⟩
  · -- maxNotAffected
    intro v hv j hj m s d hnd
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact not_affected_of_not_mem_affSet c hcore haff h1.1.1.1.1.1 h1.1.1.1.1.2
  · -- maxBound
    intro v hv j hj m s d hnd
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.1.2
  · -- maxLoopDecided
    intro v hv j hj m s d hnd hlo
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.1.1.2
    rw [Std.HashSet.contains_iff_mem.mpr hlo] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact hdecSound h2
  · -- maxOutDecided
    intro v hv j hj m s d hnd e he hsup
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := array_all_sound h1.1.2 e he
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
    rw [hc] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact hdecSound h2
  · -- maxTightParent
    intro u hu e he hnoNom j hj m s d hnd htight hsup
    have hwAct := hactOut u hu e he
    have h1 := array_all_sound (hvBoth e.target hwAct).1 j ((hll e.target hwAct j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.2
    have heqB : (mergeCandidates c c.index st e.target s d != m) = false := by
      simp [htight]
    rw [heqB, Bool.false_or] at h2
    have htp := array_all_sound (hvBoth u hu).2 e he
    have hnomF : hasPosNomArr c st e.target = false :=
      Bool.eq_false_iff.mpr fun ht => hnoNom ((hasPosNomArr_iff c (hll e.target hwAct)).mp ht)
    rcases Bool.or_eq_true_iff.mp htp with h1 | htp
    · rcases Bool.or_eq_true_iff.mp h1 with hemp | hnomT
      · exfalso; have hmem := mem_of_contains_array h2; rw [Array.isEmpty_iff.mp hemp] at hmem; simp at hmem
      · rw [hnomF] at hnomT; cases hnomT
    have hpair := array_all_sound htp (s, d) (mem_of_contains_array h2)
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
    rw [hc] at hpair; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hpair
    refine ⟨fun hd => by rw [Std.HashSet.contains_iff_mem.mpr hd] at hpair; simp at hpair, ?_⟩
    cases hlk : dualArr.getD d none with
    | none => rw [hlk] at hpair; simp at hpair
    | some nd =>
      rw [hlk] at hpair; dsimp only at hpair
      have hlk' : c.table.lookup (c.concept d).dual = some nd := by
        rcases hdual d with heq | hnone
        · exact heq.symm.trans hlk
        · rw [hnone] at hlk; cases hlk
      exact ⟨nd, Std.HashSet.contains_iff_mem.mp hpair.2, c.concept_eq_of_getElem? (Table.lookup_spec hlk')⟩

theorem certLabelsChainMaxNodes_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat} {auto? : Option RoleAuto}
    {nomTbl : NomCanonTable}
    {visMap : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))}
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : ∀ a, auto? = some a → RoleAutoCert c a)
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (hvisSound : ∀ a, auto? = some a → ChainAllVisSound c st crit a visMap)
    (hlb : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLabelsChainMaxNodes c c.index st crit affSet auto? nomTbl visMap = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g → AffectedRole p (c.role ρ') →
      (st.out.getD v #[] = #[] ∧ st.inn.getD v #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD v {}) ∨
      (∃ auto, RoleAutoCert c auto ∧ AutoAllClosed c st crit auto v ρ' g) ∨
      (¬ hasPosNom c st v ∧ NonComposedChains p ∧
       ∀ ch ∈ p.chains, ∀ b : Bool,
         RoleSubStar p (ch.head, b) (c.role ρ') →
         let word := if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body
         ∀ r₁ r₂ rest, word = r₁ :: r₂ :: rest →
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ →
              RoleSubStar p (c.role ρ₁) r₁ → ¬ hasPosNom c st u₁) ∧
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ → RoleSubStar p (c.role ρ₁) r₁ →
            ∀ fwd₂ ρ₂ u₂, GraphStep c st u₁ fwd₂ ρ₂ u₂ → RoleSubStar p (c.role ρ₂) r₂ →
              ch.body ≠ [(ch.head, false), (ch.head, false)] ∧
              rest = [] ∧ fwd₁ = false ∧ fwd₂ = false ∧ g ∈ st.labels.getD u₂ {}))) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → ¬ AffectedRole p (c.role s)) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → mergeCandidates c c.index st v s d ≤ m) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → s ∈ st.loops.getD v {} →
      d ∈ st.labels.getD v {} ∨ ∃ nd ∈ st.labels.getD v {}, c.concept nd = (c.concept d).dual) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d →
      ∀ e ∈ (st.out.getD v #[]).toList, s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∈ st.labels.getD e.target {} ∨
        ∃ nd ∈ st.labels.getD e.target {}, c.concept nd = (c.concept d).dual) ∧
    (∀ u, ActiveNode st crit u → ∀ e ∈ (st.out.getD u #[]).toList,
      ¬ hasPosNom c st e.target →
      ∀ j ∈ st.labels.getD e.target {}, ∀ m s d,
        c.table.nodes.getD j .top = .max m s d →
        mergeCandidates c c.index st e.target s d = m →
        c.index.inverse.getD s s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∉ st.labels.getD u {} ∧ ∃ nd ∈ st.labels.getD u {}, c.concept nd = (c.concept d).dual) :=
  certLabelsChainMaxNodesD_sound c hcore (fun d => by
    by_cases hd : d < c.table.concepts.size
    · exact .inl (by simp [Array.getD_eq_getD_getElem?, hd])
    · exact .inr (by simp [Array.getD_eq_getD_getElem?, hd])) haff hauto hnomTbl hvisSound hlb hll hactOut h

theorem certLabelsChainMax_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat} {auto? : Option RoleAuto}
    {nomTbl : NomCanonTable}
    {visByPair? : Option (Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)))}
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : ∀ a, auto? = some a → RoleAutoCert c a)
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (hlb : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLabelsChainMax c c.index st crit affSet auto? nomTbl visByPair? = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g → AffectedRole p (c.role ρ') →
      (st.out.getD v #[] = #[] ∧ st.inn.getD v #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD v {}) ∨
      (∃ auto, RoleAutoCert c auto ∧ AutoAllClosed c st crit auto v ρ' g) ∨
      (¬ hasPosNom c st v ∧ NonComposedChains p ∧
       ∀ ch ∈ p.chains, ∀ b : Bool,
         RoleSubStar p (ch.head, b) (c.role ρ') →
         let word := if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body
         ∀ r₁ r₂ rest, word = r₁ :: r₂ :: rest →
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ →
              RoleSubStar p (c.role ρ₁) r₁ → ¬ hasPosNom c st u₁) ∧
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ → RoleSubStar p (c.role ρ₁) r₁ →
            ∀ fwd₂ ρ₂ u₂, GraphStep c st u₁ fwd₂ ρ₂ u₂ → RoleSubStar p (c.role ρ₂) r₂ →
              ch.body ≠ [(ch.head, false), (ch.head, false)] ∧
              rest = [] ∧ fwd₁ = false ∧ fwd₂ = false ∧ g ∈ st.labels.getD u₂ {}))) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → ¬ AffectedRole p (c.role s)) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → mergeCandidates c c.index st v s d ≤ m) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → s ∈ st.loops.getD v {} →
      d ∈ st.labels.getD v {} ∨ ∃ nd ∈ st.labels.getD v {}, c.concept nd = (c.concept d).dual) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d →
      ∀ e ∈ (st.out.getD v #[]).toList, s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∈ st.labels.getD e.target {} ∨
        ∃ nd ∈ st.labels.getD e.target {}, c.concept nd = (c.concept d).dual) ∧
    (∀ u, ActiveNode st crit u → ∀ e ∈ (st.out.getD u #[]).toList,
      ¬ hasPosNom c st e.target →
      ∀ j ∈ st.labels.getD e.target {}, ∀ m s d,
        c.table.nodes.getD j .top = .max m s d →
        mergeCandidates c c.index st e.target s d = m →
        c.index.inverse.getD s s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∉ st.labels.getD u {} ∧ ∃ nd ∈ st.labels.getD u {}, c.concept nd = (c.concept d).dual) := by
  unfold certLabelsChainMax at h
  unfold certLabelsChainMaxWithVis at h
  obtain ⟨hvisOk, hnodes⟩ := Bool.and_eq_true_iff.mp h
  exact certLabelsChainMaxNodes_sound c hcore haff hauto hnomTbl
    (certLabelsChainMaxVisOk_sound c hnomTbl hvisOk) hlb hll hactOut hnodes

theorem certNominals_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certNominals c c.index st crit = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {})) ∧
    (∀ v, ActiveNode st crit v → hasPosNom c st v →
      ∀ j ∈ st.labels.getD v {}, ∀ m s d,
        c.table.nodes.getD j .top = .max m s d →
        ∀ ρ u, ActiveNode st crit u →
          (ρ, u) ∈ (st.inn.getD v #[]).toList →
          s ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).toList →
          (∃ nd ∈ st.labels.getD u {}, c.concept nd = (c.concept d).dual) ∨
          (hasPosNom c st u ∧
            ∃ r, ActiveNode st crit r ∧
              (∃ j0 ∈ st.labels.getD v {}, ∃ a0, c.table.nodes.getD j0 .top = .atom (.nom a0 true) ∧
                st.nodeOf[j0]? = some r) ∧
              (∀ jn ∈ st.labels.getD v {}, ∀ a r', c.table.nodes.getD jn .top = .atom (.nom a true) →
                st.nodeOf[jn]? = some r' → r ≤ r') ∧
              ((s ∈ st.loops.getD r {} ∧
                  (u = r ∨
                    ∃ jn ∈ st.labels.getD u {}, ∃ a, c.table.nodes.getD jn .top = .atom (.nom a true) ∧
                      jn ∈ st.labels.getD r {})) ∨
                ∃ e' ∈ (st.out.getD r #[]).toList,
                  s ∈ (c.index.superRoles.getD e'.role #[]).toList ∧
                  (e'.target = u ∨
                    ∃ jn ∈ st.labels.getD u {}, ∃ a, c.table.nodes.getD jn .top = .atom (.nom a true) ∧
                      jn ∈ st.labels.getD e'.target {})))) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a false) →
      ∃ jpos r, c.table.lookup (.nom a true) = some jpos ∧ st.nodeOf[jpos]? = some r ∧ ActiveNode st crit r) ∧
    (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
      hasPosNom c st e.target → e.count ≤ 1) := by
  unfold certNominals at h
  dsimp only at h
  have hvOk : ∀ v, ActiveNode st crit v → _ := fun v hv => by
    have h1 := parAllRangeC_sound h v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv j hj a hnd
    have h1 := array_all_sound (hvOk v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1
    cases hno : st.nodeOf[j]? with
    | none => rw [hno] at h1; cases h1
    | some r =>
      rw [hno] at h1
      obtain ⟨hrActB, heqOr⟩ := Bool.and_eq_true_iff.mp h1
      have hrAct := isActive_iff.mp hrActB
      refine ⟨r, rfl, hrAct, fun k => ?_⟩
      rcases Bool.or_eq_true_iff.mp heqOr with hrv | hsub
      · have hEq : r = v := beq_iff_eq.mp hrv; subst hEq; exact Iff.rfl
      · obtain ⟨hvr, hrv⟩ := Bool.and_eq_true_iff.mp hsub
        exact ⟨fun hk => Std.HashSet.contains_iff_mem.mp (array_all_sound hvr k ((hll v hv k).mpr hk)),
               fun hk => Std.HashSet.contains_iff_mem.mp (array_all_sound hrv k ((hll r hrAct k).mpr hk))⟩
  · intro v hv hnom j hj m s d hnd ρ u huAct hin hs
    have h1 := array_all_sound (hvOk v hv).1 j ((hll v hv j).mpr hj)
    have hnomB := (hasPosNomArr_iff c (hll v hv)).mpr hnom
    have hincNe : (st.inn.getD v #[]).isEmpty = false := by
      cases hne : (st.inn.getD v #[]).isEmpty with
      | false => rfl
      | true =>
        have hsz : (st.inn.getD v #[]).size = 0 := by simpa [Array.isEmpty] using hne
        have hlt : 0 < (st.inn.getD v #[]).toList.length := List.length_pos_of_mem hin
        rw [Array.length_toList] at hlt; omega
    rw [hnd] at h1
    simp only [hnomB, hincNe, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := array_all_sound h1 (ρ, u) hin
    have huActB : isActive st crit u = true := isActive_iff.mpr huAct
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hs)
    rw [huActB, hc] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    rcases Bool.or_eq_true_iff.mp h2 with hdualOk | hnomCase
    · cases hlk : c.table.lookup (c.concept d).dual with
      | none => rw [hlk] at hdualOk; cases hdualOk
      | some nd =>
        rw [hlk] at hdualOk
        exact .inl ⟨nd, Std.HashSet.contains_iff_mem.mp hdualOk,
          c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
    · obtain ⟨huNomB, hcanonCase⟩ := Bool.and_eq_true_iff.mp hnomCase
      generalize hrDef : (st.labelList.getD v #[]).foldl (fun acc jn =>
        match c.table.nodes.getD jn .top with
        | .atom (.nom _ true) =>
          match st.nodeOf[jn]? with
          | some r => some (match acc with | none => r | some b => min b r)
          | none => acc
        | _ => acc) none = rCanon? at hcanonCase
      cases rCanon? with
      | none => cases hcanonCase
      | some r =>
        dsimp only at hcanonCase
        obtain ⟨hcanonOk, hloopOrEdge⟩ := Bool.and_eq_true_iff.mp hcanonCase
        obtain ⟨hactAny, hselfAll⟩ := Bool.and_eq_true_iff.mp hcanonOk
        obtain ⟨hrActB, hselfAny⟩ := Bool.and_eq_true_iff.mp hactAny
        have hrAct := isActive_iff.mp hrActB
        refine .inr ⟨(hasPosNomArr_iff c (hll u huAct)).mp huNomB, r, hrAct, ?_, ?_, ?_⟩
        · obtain ⟨i, hi, h0Ok⟩ := Array.any_eq_true.mp hselfAny
          let j0 := (st.labelList.getD v #[])[i]
          have hj0 : j0 ∈ st.labels.getD v {} := (hll v hv j0).mp (Array.getElem_mem_toList hi)
          cases hnd0 : c.table.nodes.getD j0 .top with
          | atom c0 =>
            rw [hnd0] at h0Ok
            cases c0 with
            | nom a0 pol =>
              cases pol with
              | true => exact ⟨j0, hj0, a0, hnd0, beq_iff_eq.mp h0Ok⟩
              | false => cases h0Ok
            | _ => cases h0Ok
          | _ => rw [hnd0] at h0Ok; cases h0Ok
        · intro jn hjn a r' hndN hnoN
          have h3 := array_all_sound hselfAll jn ((hll v hv jn).mpr hjn)
          rw [hndN, hnoN] at h3
          exact decide_eq_true_eq.mp h3
        · rcases Bool.or_eq_true_iff.mp hloopOrEdge with hloopCase | houtAny
          · obtain ⟨hsLoopB, huMatch⟩ := Bool.and_eq_true_iff.mp hloopCase
            refine .inl ⟨Std.HashSet.contains_iff_mem.mp hsLoopB, ?_⟩
            rcases Bool.or_eq_true_iff.mp huMatch with heq | hany
            · exact .inl (beq_iff_eq.mp heq)
            · obtain ⟨k, hk, hknOk⟩ := Array.any_eq_true.mp hany
              let jn := (st.labelList.getD u #[])[k]
              have hjnU : jn ∈ st.labels.getD u {} := (hll u huAct jn).mp (Array.getElem_mem_toList hk)
              cases hndN : c.table.nodes.getD jn .top with
              | atom c0 =>
                rw [hndN] at hknOk
                cases c0 with
                | nom a pol =>
                  cases pol with
                  | true => exact .inr ⟨jn, hjnU, a, hndN, Std.HashSet.contains_iff_mem.mp hknOk⟩
                  | false => cases hknOk
                | _ => cases hknOk
              | _ => rw [hndN] at hknOk; cases hknOk
          · obtain ⟨i, hi, he'Ok⟩ := Array.any_eq_true.mp houtAny
            obtain ⟨hs', ht'⟩ := Bool.and_eq_true_iff.mp he'Ok
            refine .inr ⟨(st.out.getD r #[])[i], Array.getElem_mem_toList hi,
              Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hs'), ?_⟩
            rcases Bool.or_eq_true_iff.mp ht' with heq | hany
            · exact .inl (beq_iff_eq.mp heq)
            · obtain ⟨k, hk, hknOk⟩ := Array.any_eq_true.mp hany
              let jn := (st.labelList.getD u #[])[k]
              have hjnU : jn ∈ st.labels.getD u {} := (hll u huAct jn).mp (Array.getElem_mem_toList hk)
              cases hndN : c.table.nodes.getD jn .top with
              | atom c0 =>
                rw [hndN] at hknOk
                cases c0 with
                | nom a pol =>
                  cases pol with
                  | true => exact .inr ⟨jn, hjnU, a, hndN, Std.HashSet.contains_iff_mem.mp hknOk⟩
                  | false => cases hknOk
                | _ => cases hknOk
              | _ => rw [hndN] at hknOk; cases hknOk
  · intro v hv j hj a hnd
    have h1 := array_all_sound (hvOk v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    cases hlk : c.table.lookup (.nom a true) with
    | none => rw [hlk] at h1; cases h1
    | some jpos =>
      rw [hlk] at h1; dsimp only at h1
      cases hno : st.nodeOf[jpos]? with
      | none => rw [hno] at h1; cases h1
      | some r =>
        rw [hno] at h1; dsimp only at h1
        exact ⟨jpos, r, rfl, hno, isActive_iff.mp h1⟩
  · intro v hv e he hnom
    have h1 := array_all_sound (hvOk v hv).2 e he
    have hnomB := (hasPosNomArr_iff c (hll e.target (hactOut v hv e he))).mpr hnom
    rw [hnomB] at h1; simp only [Bool.not_true, Bool.or_false, decide_eq_true_eq] at h1
    exact h1

theorem certData_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {posSet : Std.HashSet Nat} (hpos : checkPosSetClosed c posSet = true)
    (h : certData c st crit posSet = true) :
    (∀ v, ActiveNode st crit v → nodeData c.table st v ≠ [] →
      (mkSubjectsDataCSP p [(0, nodeData c.table st v)] []).isSROIQD = true ∧
      (solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st v)] [])).isSome = true) ∧
    (∀ v, ActiveNode st crit v → ∀ k, k < c.table.concepts.size →
      (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
      isPosDataConcept (c.concept k) = true → k ∉ st.labels.getD v {} →
      (∀ d ∈ nodeData c.table st v, ∀ low, dataLower d = some low →
        dataImplies p low (c.concept k) = some false) ∨
      dataSolRefutes (c.concept k)
        ((solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st v)] [])).getD []) = true) := by
  unfold certData at h
  dsimp only at h
  obtain ⟨hdaOk, hnodes⟩ := Bool.and_eq_true_iff.mp h
  have hvOk : ∀ v, ActiveNode st crit v → nodeData c.table st v ≠ [] → _ := fun v hv hne => by
    have h1 := parAllRangeC_sound hnodes v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    have hneB : (nodeData c.table st v).isEmpty = false := by
      cases hds : nodeData c.table st v with
      | nil => exact absurd hds hne
      | cons _ _ => rfl
    rw [hact, Bool.not_true, ite_eq_right (by decide), hneB, ite_eq_right (by decide)] at h1
    exact Bool.and_eq_true_iff.mp h1
  refine ⟨fun v hv hne => Bool.and_eq_true_iff.mp (hvOk v hv hne).1,
    fun v hv k hklt hpt hdata hkNot => ?_⟩
  by_cases hne : nodeData c.table st v = []
  · exact .inl fun d hd => by rw [hne] at hd; simp at hd
  have hkPos : k ∈ posSet := mem_posSet_of_tbox_posSubterm c hpos hpt
  have hkIn := mem_of_arrayContainsSetC (by
    have h1 := allHashSet_sound hdaOk k hkPos
    simp only [hklt, decide_true, hdata, Bool.and_self, Bool.not_true, Bool.false_or] at h1
    exact h1)
  have h2 := array_all_sound (hvOk v hv hne).2 k hkIn
  have hnotB : (st.labels.getD v {}).contains k = false := by
    cases hc : (st.labels.getD v {}).contains k with
    | false => rfl
    | true => exact absurd (Std.HashSet.contains_iff_mem.mp hc) hkNot
  rw [hnotB, Bool.false_or] at h2
  rcases Bool.or_eq_true_iff.mp h2 with hsr | hall
  · exact .inr hsr
  · refine .inl fun d hd low hlow => ?_
    have h3 := List.all_eq_true.mp hall d hd
    rw [hlow] at h3; dsimp only at h3
    exact beq_iff_eq.mp h3

theorem checkChainExistAuto_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {auto : RoleAuto} {nomTbl : NomCanonTable} {chainExistTriples : Array (Nat × Nat × Nat)}
    (hauto : RoleAutoCert c auto)
    (htbl : checkNomCanonTable c st crit nomTbl = true)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hcoo : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}))
    (h : checkChainExistAuto c.index st crit auto nomTbl chainExistTriples = true)
    {v k r f : Nat} (hv : ActiveNode st crit v) (hrlt : r < c.table.roles.size)
    (hmem : (k, r, f) ∈ chainExistTriples.toList)
    (hkNot : k ∉ st.labels.getD v {}) :
    AutoExistClosed c st crit auto v r f := by
  unfold checkChainExistAuto at h
  have hne : chainExistTriples.isEmpty = false := by
    cases hemp : chainExistTriples.isEmpty with
    | false => rfl
    | true => rw [Array.isEmpty_iff.mp hemp] at hmem; simp at hmem
  rw [hne, ite_eq_right (by decide)] at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hreachOk, haccMapOk⟩, hinitMapOk⟩, hrevStepOk⟩, hwitBaseOk⟩,
    hwitStepOk⟩, hwitInitOk⟩
  have hcan := (checkNomCanonTable_sound c htbl).1
  let w := buildChainExistWitness c.index st crit auto nomTbl chainExistTriples
  let q0 := auto.init.getD r 0
  have hrTriple := Bool.and_eq_true_iff.mp (array_all_sound hreachOk (k, r, f) hmem)
  have hreach : ∀ q, AutoReach auto q0 q →
      q < auto.numStates ∧ q ∈ w.reachByRole.getD r {} := by
    intro q hqr
    induction hqr with
    | refl =>
      exact ⟨hauto.wf.initLt r hrlt, Std.HashSet.contains_iff_mem.mp hrTriple.1⟩
    | step _ hst ih =>
      obtain ⟨hq1lt, hq1Mem⟩ := ih
      obtain ⟨haMem, hq2lt⟩ := hauto.wf.stepMemList _ hq1lt _ _ hst
      have hq1All := allHashSet_sound hrTriple.2 _ hq1Mem
      exact ⟨hq2lt, Std.HashSet.contains_iff_mem.mp (array_all_sound hq1All (_, _) haMem)⟩
  have hinitK := mem_of_contains_array (array_all_sound hinitMapOk (k, r, f) hmem)
  refine ⟨fun u q => f ∈ w.witnessedAt.getD (u, q) {}, ?_, ?_, ?_⟩
  · -- ¬ B (canonNom v) q0
    intro hwt
    have hcvSpec := canonNom_spec_of_nomCoo c hll hcoo hv
    obtain ⟨fs, hget, hfFs⟩ := mem_getD_hashMap_hashSet hwt
    have h1 := parAllHashMap_sound hwitInitOk (canonNom c st crit v, q0) fs hget
    rw [isActive_iff.mpr hcvSpec.1, Bool.not_true, Bool.false_or] at h1
    have h2 := allHashSet_sound h1 f hfFs
    have hk := Std.HashSet.contains_iff_mem.mp (array_all_sound h2 k hinitK)
    exact hkNot ((hcvSpec.2.2.1 k).mpr hk)
  · -- nullable filler base
    intro u q hu huCan hqr hnull hfU
    have hqMem := (hreach q hqr).2
    have hacc1 := allHashSet_sound (array_all_sound haccMapOk (k, r, f) hmem) q hqMem
    rw [hnull, Bool.not_true, Bool.false_or] at hacc1
    have h1 := parAllRangeC_sound hwitBaseOk u hu.1
    rw [isActive_iff.mpr hu, hcan u hu, huCan] at h1
    simp only [Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := array_all_sound h1 f ((hll u hu f).mpr hfU)
    have h3 := array_all_sound h2 q (mem_of_contains_array hacc1)
    exact Std.HashSet.contains_iff_mem.mp h3
  · -- backward step
    intro u u' a q q' hu huCan _ _ hqr hrev hst hwt
    have hqlt := (hreach q hqr).1
    have haMem := (hauto.wf.stepMemList q hqlt a q' hst).1
    have hqRev := mem_of_contains_array (array_all_sound (allRange_sound hrevStepOk q hqlt) (a, q') haMem)
    obtain ⟨fs, hget, hfFs⟩ := mem_getD_hashMap_hashSet hwt
    have h1 := allCanonRevGraphSteps_sound c htbl (parAllHashMap_sound hwitStepOk (u', q') fs hget) hrev
    rw [isActive_iff.mpr hu, hcan u hu, huCan, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.false_or] at h1
    have h2 := array_all_sound h1 q hqRev
    exact Std.HashSet.contains_iff_mem.mp (allHashSet_sound h2 f hfFs)

theorem noRoleAnywhere_sound {c : CoreTBox p} {st : State} {crit : Array Bool} {ρ : Nat}
    (h : noRoleAnywhere c.index st crit ρ = true) :
    ∀ w, ActiveNode st crit w →
      ρ ∉ st.loops.getD w {} ∧
      (∀ e ∈ (st.out.getD w #[]).toList,
        ρ ∉ (c.index.superRoles.getD e.role #[]).toList ∧
        ρ ∉ (c.index.superRoles.getD (c.index.inverse.getD e.role e.role) #[]).toList) := by
  intro w hw
  have h1 := parAllRangeC_sound h w hw.1
  rw [isActive_iff.mpr hw, Bool.not_true, Bool.false_or] at h1
  obtain ⟨hlo, hout⟩ := Bool.and_eq_true_iff.mp h1
  refine ⟨fun hmem => (by rw [Std.HashSet.contains_iff_mem.mpr hmem] at hlo; cases hlo), fun e he => ?_⟩
  have h2 := array_all_sound hout e he
  obtain ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.mp h2
  exact ⟨fun hmem => (by rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hmem)] at h2a; cases h2a),
         fun hmem => (by rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hmem)] at h2b; cases h2b)⟩

theorem dataEdgesDisjoint_sound {dp : IRI} {su sv : List DataEdge}
    (h : dataEdgesDisjoint dp su sv = true) :
    ∀ val : Value, ¬ ((dp, 0, val) ∈ su ∧ (dp, 0, val) ∈ sv) := by
  intro val ⟨hu, hv⟩
  have h1 := List.all_eq_true.mp h (dp, 0, val) hu
  simp only [bne_self_eq_false, Bool.false_or, Bool.not_eq_true'] at h1
  have h2 : sv.any (fun e' => e'.1 == dp && e'.2.1 == 0 && e'.2.2 == val) = true :=
    List.any_eq_true.mpr ⟨(dp, 0, val), hv, by simp⟩
  rw [h2] at h1; cases h1

theorem certKeys_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat}
    (haff : checkAffSetClosed c c.index affSet = true)
    (h : certKeys c c.index st crit affSet = true) :
    ∀ k ∈ p.keys, ∀ u v, ActiveNode st crit u → ActiveNode st crit v → u ≠ v →
      (∃ nd ∈ st.labels.getD u {}, c.concept nd = k.cls.dual) ∨
      (∃ nd ∈ st.labels.getD v {}, c.concept nd = k.cls.dual) ∨
      (∃ dp ∈ k.dataProps, ∀ val : Value,
        ¬ ((dp, 0, val) ∈ nodeDataSol c st u ∧ (dp, 0, val) ∈ nodeDataSol c st v)) ∨
      (∃ r ∈ k.objProps, ¬ AffectedRole p r ∧
        ∃ ρ, c.table.lookupRole r = some ρ ∧
          ∀ w, ActiveNode st crit w →
            ρ ∉ st.loops.getD w {} ∧
            (∀ e ∈ (st.out.getD w #[]).toList,
              ρ ∉ (c.index.superRoles.getD e.role #[]).toList ∧
              ρ ∉ (c.index.superRoles.getD (c.index.inverse.getD e.role e.role) #[]).toList)) := by
  intro k hk u v hu hv hne
  unfold certKeys at h
  have hneKeys : p.keys.isEmpty = false := by
    cases hpk : p.keys with
    | nil => rw [hpk] at hk; cases hk
    | cons _ _ => rfl
  rw [hneKeys] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hkOk := List.all_eq_true.mp h k hk
  split at hkOk
  · rename_i hObj
    right; right; right
    obtain ⟨r, hrMem, hrOk⟩ := List.any_eq_true.mp hObj
    cases hlk : c.table.lookupRole r with
    | none => rw [hlk] at hrOk; cases hrOk
    | some ρ =>
      rw [hlk] at hrOk
      obtain ⟨hnaff, hnoR⟩ := Bool.and_eq_true_iff.mp hrOk
      have hspec := Table.lookupRole_spec hlk
      have hρlt := Table.lt_of_getElem? hspec
      have hreq := c.role_eq_of_getElem? hspec
      refine ⟨r, hrMem, by rw [← hreq]; exact not_affected_of_not_mem_affSet c hcore haff hρlt (by simpa using hnaff),
        ρ, hlk, noRoleAnywhere_sound hnoR⟩
  · obtain ⟨hcov, hpairs⟩ := Bool.and_eq_true_iff.mp hkOk
    have hruled : ∀ w, (
        (match c.table.lookup k.cls.dual with
         | some nd => (st.labels.getD w {}).contains nd
         | none => false) ||
        k.dataProps.any fun dp =>
          (nodeData c.table st w).isEmpty ||
          !(nodeDataSol c st w).any fun e => e.1 == dp && e.2.1 == 0) = true →
        (∃ nd ∈ st.labels.getD w {}, c.concept nd = k.cls.dual) ∨
        (∃ dp ∈ k.dataProps, ∀ val : Value, (dp, 0, val) ∉ nodeDataSol c st w) := by
      intro w hwR
      rcases Bool.or_eq_true_iff.mp hwR with hcls | hdpAny
      · left
        cases hlk : c.table.lookup k.cls.dual with
        | none => rw [hlk] at hcls; cases hcls
        | some nd =>
          rw [hlk] at hcls
          exact ⟨nd, Std.HashSet.contains_iff_mem.mp hcls, c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
      · right
        obtain ⟨dp, hdpMem, hdpOk⟩ := List.any_eq_true.mp hdpAny
        refine ⟨dp, hdpMem, fun val hval => ?_⟩
        rcases Bool.or_eq_true_iff.mp hdpOk with hempty | hnoEdge
        · simp only [nodeDataSol, hempty, ↓reduceIte, List.not_mem_nil] at hval
        · have hany : (nodeDataSol c st w).any (fun e => e.1 == dp && e.2.1 == 0) = true :=
            List.any_eq_true.mpr ⟨(dp, 0, val), hval, by simp⟩
          rw [hany] at hnoEdge; cases hnoEdge
    have huCov := allRange_sound hcov u hu.1
    rw [isActive_iff.mpr hu, Bool.not_true, Bool.false_or] at huCov
    rcases Bool.or_eq_true_iff.mp huCov with huCand | huOut
    · have hvCov := allRange_sound hcov v hv.1
      rw [isActive_iff.mpr hv, Bool.not_true, Bool.false_or] at hvCov
      rcases Bool.or_eq_true_iff.mp hvCov with hvCand | hvOut
      · have huMem := mem_of_arrayContainsSetC huCand
        have hvMem := mem_of_arrayContainsSetC hvCand
        have hp := array_all_sound (array_all_sound hpairs u huMem) v hvMem
        have hbeq : (u == v) = false := beq_false_of_ne hne
        rw [hbeq, Bool.false_or] at hp
        obtain ⟨dp, hdpMem, hdisj⟩ := List.any_eq_true.mp hp
        exact .inr (.inr (.inl ⟨dp, hdpMem, dataEdgesDisjoint_sound hdisj⟩))
      · rcases hruled v hvOut with hclsV | ⟨dp, hdpMem, hnoV⟩
        · exact .inr (.inl hclsV)
        · exact .inr (.inr (.inl ⟨dp, hdpMem, fun val h => hnoV val h.2⟩))
    · rcases hruled u huOut with hclsU | ⟨dp, hdpMem, hnoU⟩
      · exact .inl hclsU
      · exact .inr (.inr (.inl ⟨dp, hdpMem, fun val h => hnoU val h.1⟩))

end Sabrina.OWL2.SatGraph.Verification
