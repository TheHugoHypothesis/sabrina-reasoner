import Std.Data.HashMap
import Std.Data.HashSet
import Sabrina.Calculi.Saturation.ParallelEL
import Sabrina.Calculi.Saturation.Horn.Normalize

/-! # Horn-$\mathcal{SHI}$ Consequence-Based Saturator & Kernel-Verified Checker

Implements a fast integer-interned worklist saturator for Horn-$\mathcal{SHI}$
(conjunctions, existentials, universals, inverse roles, disjointness/bottom,
role hierarchies, reflexivity, and arbitrary-length role chains) paired with a
parallel linear-time kernel-verified derivation checker (`checkCBSound`):

1. **Certificate types (`RoleFact`, `SubFact`, `LinkFact`, `CBCert`)**:
   Every derived role inclusion `r ⊑* s`, context subsumption `⋀ H ⊑ c`, and
   existential context link `⋀ H ⊑ ∃r.(⋀ K)` records a compact rank-stratified
   justification.
2. **Parallel $O(|R| + |S| + |L|)$ verifier (`checkCBSound`)**:
   Uses `ParallelEL.allRangePar` across worker shards. Proved 100% sound by strong
   induction on derivation rank (`checkCBSound_holds`, `checkCBSound_entails_sub`,
   `checkCBSound_entails_unsat`).
3. **Fast worklist saturator (`saturateHornSHI`)**:
   Inverted trigger indices, batched universal strengthening on `exIntro` and
   `allProp`, incoming-link wakeups for `exElim`/`invAll`/`botLink`, bidirectional
   role-chain link composition, and configurable context caps so lower-bound
   saturation is always fast and bounded even on cyclic non-Horn ontologies.
4. **Verified entry point (`runHornCB`)**:
   Extracts Horn-$\mathcal{SHIQ}$ axioms, saturates, kernel-verifies the
   derivation certificate, and returns certified `(a, b)` named-class subsumptions
   and unsatisfiable named classes (`runHornCB_subs_sound`, `runHornCB_unsats_sound`).

Zero `sorry`, zero `admit`, strictly standard Lean 4 core axioms
(`[propext, Classical.choice, Quot.sound]`). -/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.ParallelEL

/-! ### 1. Derivation Certificate Types & Semantics -/

/-- Justification for a derived role inclusion `r ⊑* s`. -/
inductive RoleJust where
  | refl
  | ax (axIdx : Nat)
  | trans (f1 f2 : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A certified role inclusion `r ⊑* s` with index-stratified justification. -/
structure RoleFact where
  r : Nat
  s : Nat
  just : RoleJust
  deriving DecidableEq, Repr, Inhabited

/-- Justification for a derived context subsumption `⋀ contexts[h] ⊑ c`. -/
inductive SubJust where
  | inCtx (pos : Nat)
  | top
  | conj (axIdx : Nat) (prems : Array Nat)
  | exElim (axIdx linkIdx rfIdx subKIdx : Nat)
  | invAll (axIdx linkIdx rfIdx subKIdx : Nat)
  | botLink (linkIdx subKBotIdx : Nat)
  | reflAll (reflAxIdx rfIdx allAxIdx subAIdx : Nat)
  | parentMerge (maxAxIdx link1Idx rf1Idx subHBIdx subKAIdx link2Idx rf2Idx subK2BIdx subK2CIdx : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A certified context subsumption `⋀ contexts[h] ⊑ c` with rank-stratified justification. -/
structure SubFact where
  h : Nat
  c : Nat
  rank : Nat
  just : SubJust
  deriving DecidableEq, Repr, Inhabited

/-- Justification for a derived existential context link `⋀ contexts[h] ⊑ ∃r.(⋀ contexts[k])`. -/
inductive LinkJust where
  | exIntro (axIdx subAIdx : Nat) (allPrems : Array (Nat × Nat × Nat))
  | allProp (prevLinkIdx : Nat) (allPrems : Array (Nat × Nat × Nat))
  | chainComp (axIdx link1Idx rf1Idx link2Idx rf2Idx : Nat)
  | reflLink (reflAxIdx rfIdx : Nat)
  | siblingMerge (maxAxIdx subAIdx link1Idx rf1Idx subK1BIdx link2Idx rf2Idx subK2BIdx : Nat)
  | parentInv (maxAxIdx link1Idx rf1Idx subHBIdx subKAIdx link2Idx rf2Idx subK2BIdx : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A certified existential context link `⋀ contexts[h] ⊑ ∃r.(⋀ contexts[k])`. -/
structure LinkFact where
  h : Nat
  r : Nat
  k : Nat
  rank : Nat
  just : LinkJust
  deriving DecidableEq, Repr, Inhabited

/-- Complete rank-stratified consequence-based derivation certificate. -/
structure CBCert where
  contexts : Array (Array Nat)
  roleFacts : Array RoleFact
  subFacts : Array SubFact
  linkFacts : Array LinkFact
  deriving Repr, Inhabited

/-- Semantics of a context `ctx : Array Nat` at domain element `x`: conjunction of all members. -/
def ctxHolds {dm : DatatypeMap} (t : CBTable) (i : Interpretation dm)
    (x : i.Object) (ctx : Array Nat) : Prop :=
  ∀ c ∈ ctx.toList, classHolds i x (t.exprOf c)

def RoleFact.holds {dm : DatatypeMap} (t : CBTable) (i : Interpretation dm) (rf : RoleFact) : Prop :=
  ∀ x y, rolePath i (t.roleOf rf.r) x y → rolePath i (t.roleOf rf.s) x y

def SubFact.holds {dm : DatatypeMap} (t : CBTable) (ctxs : Array (Array Nat))
    (i : Interpretation dm) (sf : SubFact) : Prop :=
  ∀ ctx, ctxs[sf.h]? = some ctx →
    ∀ x, ctxHolds t i x ctx → classHolds i x (t.exprOf sf.c)

def LinkFact.holds {dm : DatatypeMap} (t : CBTable) (ctxs : Array (Array Nat))
    (i : Interpretation dm) (lf : LinkFact) : Prop :=
  ∀ ctxH ctxK, ctxs[lf.h]? = some ctxH → ctxs[lf.k]? = some ctxK →
    ∀ x, ctxHolds t i x ctxH →
      ∃ y, rolePath i (t.roleOf lf.r) x y ∧ ctxHolds t i y ctxK

/-! ### 2. Linear-Time Kernel-Verified Certificate Checker -/

/-- Check a single role inclusion fact at index `idx` (transitive premises must have index `< idx`). -/
def checkRoleFact (norm : NormResult) (cert : CBCert) (idx : Nat) : Bool :=
  match cert.roleFacts[idx]? with
  | none => false
  | some rf =>
    match rf.just with
    | .refl => rf.r == rf.s
    | .ax axIdx =>
      match norm.axioms[axIdx]? with
      | some (.roleSub r s) => r == rf.r && s == rf.s
      | _ => false
    | .trans f1 f2 =>
      f1 < idx && f2 < idx &&
      match cert.roleFacts[f1]?, cert.roleFacts[f2]? with
      | some rf1, some rf2 => rf1.r == rf.r && rf1.s == rf2.r && rf2.s == rf.s
      | _, _ => false

/-- Check one batched universal premise `(allAxIdx, subAllAIdx, rfIdx)` for `(h, r, myRank)`:
    returns `some d` where `H ⊑ ∀r.d` is certified at rank `< myRank`. -/
def checkAllPrem (norm : NormResult) (cert : CBCert) (h r myRank : Nat)
    (prem : Nat × Nat × Nat) : Option Nat :=
  let (allAxIdx, subAllAIdx, rfIdx) := prem
  match norm.axioms[allAxIdx]?, cert.subFacts[subAllAIdx]?, cert.roleFacts[rfIdx]? with
  | some (.allR a s d), some sfA, some rf =>
    if sfA.h == h && sfA.c == a && sfA.rank < myRank && rf.r == r && rf.s == s then
      some d
    else none
  | _, _, _ => none

/-- Check that every element of `allPrems` is valid for `(h, r, myRank)`. -/
def checkAllPrems (norm : NormResult) (cert : CBCert) (h r myRank : Nat)
    (allPrems : Array (Nat × Nat × Nat)) : Bool :=
  allRangeSeq (fun j =>
    match allPrems[j]? with
    | some p => (checkAllPrem norm cert h r myRank p).isSome
    | none => false) 0 allPrems.size

/-- Check whether `c` is delivered by some universal premise in `allPrems`. -/
def deliveredByAllPrems (norm : NormResult) (cert : CBCert) (h r myRank : Nat)
    (allPrems : Array (Nat × Nat × Nat)) (c : Nat) : Bool :=
  allPrems.any fun p => checkAllPrem norm cert h r myRank p == some c

/-- Check a single `SubFact` at index `idx` (strictly rank-decreasing premises). -/
def checkSubFact (norm : NormResult) (cert : CBCert) (idx : Nat) : Bool :=
  match cert.subFacts[idx]? with
  | none => false
  | some sf =>
    match sf.just with
    | .inCtx pos =>
      match cert.contexts[sf.h]? with
      | some ctx => ctx[pos]? == some sf.c
      | none => false
    | .top => sf.c == 0
    | .conj axIdx prems =>
      match norm.axioms[axIdx]? with
      | some (.sub lhs rhs) =>
        rhs == sf.c && prems.size == lhs.size &&
        allRangeSeq (fun j =>
          match lhs[j]?, prems[j]? with
          | some a, some pIdx =>
            match cert.subFacts[pIdx]? with
            | some sfP => sfP.h == sf.h && sfP.c == a && sfP.rank < sf.rank
            | none => false
          | _, _ => false) 0 lhs.size
      | _ => false
    | .exElim axIdx linkIdx rfIdx subKIdx =>
      match norm.axioms[axIdx]?, cert.linkFacts[linkIdx]?, cert.roleFacts[rfIdx]?,
            cert.subFacts[subKIdx]? with
      | some (.existL s a b), some lf, some rf, some sfK =>
        b == sf.c && lf.h == sf.h && lf.rank < sf.rank &&
        rf.r == lf.r && rf.s == s &&
        sfK.h == lf.k && sfK.c == a && sfK.rank < sf.rank &&
        (cert.contexts[lf.k]?).isSome
      | _, _, _, _ => false
    | .invAll axIdx linkIdx rfIdx subKIdx =>
      match norm.axioms[axIdx]?, cert.linkFacts[linkIdx]?, cert.roleFacts[rfIdx]?,
            cert.subFacts[subKIdx]? with
      | some (.allR a sInv b), some lf, some rf, some sfK =>
        b == sf.c && lf.h == sf.h && lf.rank < sf.rank &&
        rf.r == lf.r && rf.s == invRole sInv &&
        sfK.h == lf.k && sfK.c == a && sfK.rank < sf.rank &&
        (cert.contexts[lf.k]?).isSome
      | _, _, _, _ => false
    | .botLink linkIdx subKBotIdx =>
      match cert.linkFacts[linkIdx]?, cert.subFacts[subKBotIdx]? with
      | some lf, some sfK =>
        sf.c == 1 && lf.h == sf.h && lf.rank < sf.rank &&
        sfK.h == lf.k && sfK.c == 1 && sfK.rank < sf.rank &&
        (cert.contexts[lf.k]?).isSome
      | _, _ => false
    | .reflAll reflAxIdx rfIdx allAxIdx subAIdx =>
      match norm.axioms[reflAxIdx]?, cert.roleFacts[rfIdx]?,
            norm.axioms[allAxIdx]?, cert.subFacts[subAIdx]? with
      | some (.roleRefl r0), some rf, some (.allR a s b), some sfA =>
        b == sf.c && rf.r == r0 && rf.s == s &&
        sfA.h == sf.h && sfA.c == a && sfA.rank < sf.rank
      | _, _, _, _ => false
    | .parentMerge maxAxIdx link1Idx rf1Idx subHBIdx subKAIdx link2Idx rf2Idx subK2BIdx subK2CIdx =>
      match norm.axioms[maxAxIdx]?, cert.linkFacts[link1Idx]?, cert.roleFacts[rf1Idx]?,
            cert.subFacts[subHBIdx]?, cert.subFacts[subKAIdx]?,
            cert.linkFacts[link2Idx]?, cert.roleFacts[rf2Idx]?,
            cert.subFacts[subK2BIdx]?, cert.subFacts[subK2CIdx]? with
      | some (.maxOne a s b), some l1, some rf1, some sfHB, some sfKA,
        some l2, some rf2, some sfK2B, some sfK2C =>
        l1.h == sf.h && l1.rank < sf.rank &&
        rf1.r == l1.r && rf1.s == invRole s &&
        sfHB.h == sf.h && sfHB.c == b && sfHB.rank < sf.rank &&
        sfKA.h == l1.k && sfKA.c == a && sfKA.rank < sf.rank &&
        l2.h == l1.k && l2.rank < sf.rank &&
        rf2.r == l2.r && rf2.s == s &&
        sfK2B.h == l2.k && sfK2B.c == b && sfK2B.rank < sf.rank &&
        sfK2C.h == l2.k && sfK2C.c == sf.c && sfK2C.rank < sf.rank &&
        (cert.contexts[l1.k]?).isSome && (cert.contexts[l2.k]?).isSome
      | _, _, _, _, _, _, _, _, _ => false

/-- Check a single `LinkFact` at index `idx` (strictly rank-decreasing premises). -/
def checkLinkFact (norm : NormResult) (cert : CBCert) (idx : Nat) : Bool :=
  match cert.linkFacts[idx]? with
  | none => false
  | some lf =>
    match cert.contexts[lf.k]? with
    | none => false
    | some ctxK =>
      match lf.just with
      | .exIntro axIdx subAIdx allPrems =>
        match norm.axioms[axIdx]?, cert.subFacts[subAIdx]? with
        | some (.existR a r b), some sfA =>
          r == lf.r && sfA.h == lf.h && sfA.c == a && sfA.rank < lf.rank &&
          checkAllPrems norm cert lf.h lf.r lf.rank allPrems &&
          ctxK.all fun c => c == b || deliveredByAllPrems norm cert lf.h lf.r lf.rank allPrems c
        | _, _ => false
      | .allProp prevLinkIdx allPrems =>
        match cert.linkFacts[prevLinkIdx]? with
        | some prevLf =>
          match cert.contexts[prevLf.k]? with
          | none => false
          | some ctxK0 =>
            prevLf.h == lf.h && prevLf.r == lf.r && prevLf.rank < lf.rank &&
            checkAllPrems norm cert lf.h lf.r lf.rank allPrems &&
            ctxK.all fun c =>
              ctxK0.contains c || deliveredByAllPrems norm cert lf.h lf.r lf.rank allPrems c
        | none => false
      | .chainComp axIdx link1Idx rf1Idx link2Idx rf2Idx =>
        match norm.axioms[axIdx]?, cert.linkFacts[link1Idx]?, cert.roleFacts[rf1Idx]?,
              cert.linkFacts[link2Idx]?, cert.roleFacts[rf2Idx]? with
        | some (.roleChain s1 s2 s), some l1, some rf1, some l2, some rf2 =>
          s == lf.r && l1.h == lf.h && l1.rank < lf.rank &&
          rf1.r == l1.r && rf1.s == s1 &&
          l2.h == l1.k && l2.k == lf.k && l2.rank < lf.rank &&
          rf2.r == l2.r && rf2.s == s2 &&
          (cert.contexts[l1.k]?).isSome
        | _, _, _, _, _ => false
      | .reflLink reflAxIdx rfIdx =>
        match norm.axioms[reflAxIdx]?, cert.roleFacts[rfIdx]? with
        | some (.roleRefl r0), some rf =>
          lf.k == lf.h && rf.r == r0 && rf.s == lf.r
        | _, _ => false
      | .siblingMerge maxAxIdx subAIdx link1Idx rf1Idx subK1BIdx link2Idx rf2Idx subK2BIdx =>
        match norm.axioms[maxAxIdx]?, cert.subFacts[subAIdx]?,
              cert.linkFacts[link1Idx]?, cert.roleFacts[rf1Idx]?, cert.subFacts[subK1BIdx]?,
              cert.linkFacts[link2Idx]?, cert.roleFacts[rf2Idx]?, cert.subFacts[subK2BIdx]? with
        | some (.maxOne a s b), some sfA, some l1, some rf1, some sfK1B,
          some l2, some rf2, some sfK2B =>
          match cert.contexts[l1.k]?, cert.contexts[l2.k]? with
          | some ctxK1, some ctxK2 =>
            sfA.h == lf.h && sfA.c == a && sfA.rank < lf.rank &&
            l1.h == lf.h && l1.r == lf.r && l1.rank < lf.rank &&
            rf1.r == l1.r && rf1.s == s &&
            sfK1B.h == l1.k && sfK1B.c == b && sfK1B.rank < lf.rank &&
            l2.h == lf.h && l2.rank < lf.rank &&
            rf2.r == l2.r && rf2.s == s &&
            sfK2B.h == l2.k && sfK2B.c == b && sfK2B.rank < lf.rank &&
            ctxK.all fun c => ctxK1.contains c || ctxK2.contains c
          | _, _ => false
        | _, _, _, _, _, _, _, _ => false
      | .parentInv maxAxIdx link1Idx rf1Idx subHBIdx subKAIdx link2Idx rf2Idx subK2BIdx =>
        match norm.axioms[maxAxIdx]?, cert.linkFacts[link1Idx]?, cert.roleFacts[rf1Idx]?,
              cert.subFacts[subHBIdx]?, cert.subFacts[subKAIdx]?,
              cert.linkFacts[link2Idx]?, cert.roleFacts[rf2Idx]?,
              cert.subFacts[subK2BIdx]? with
        | some (.maxOne a s b), some l1, some rf1, some sfHB, some sfKA,
          some l2, some rf2, some sfK2B =>
          l1.h == lf.h && l1.k == lf.k && l1.rank < lf.rank &&
          rf1.r == l1.r && rf1.s == invRole s &&
          sfHB.h == lf.h && sfHB.c == b && sfHB.rank < lf.rank &&
          sfKA.h == l1.k && sfKA.c == a && sfKA.rank < lf.rank &&
          l2.h == l1.k && invRole l2.r == lf.r && l2.rank < lf.rank &&
          rf2.r == l2.r && rf2.s == s &&
          sfK2B.h == l2.k && sfK2B.c == b && sfK2B.rank < lf.rank &&
          (cert.contexts[l2.k]?).isSome
        | _, _, _, _, _, _, _, _ => false

/-- Parallel linear-time soundness verifier for a consequence-based derivation certificate. -/
def checkCBSound (norm : NormResult) (cert : CBCert) (numWorkers : Nat := 8) : Bool :=
  allRangePar cert.roleFacts.size (checkRoleFact norm cert) numWorkers &&
  allRangePar cert.subFacts.size (checkSubFact norm cert) numWorkers &&
  allRangePar cert.linkFacts.size (checkLinkFact norm cert) numWorkers

/-! ### 3. Kernel Soundness Proofs for `checkCBSound` -/

private theorem mem_toList_of_getElem? {α : Type} {xs : Array α} {idx : Nat} {v : α}
    (h : xs[idx]? = some v) : v ∈ xs.toList := by
  have hlt : idx < xs.size := by
    apply Classical.byContradiction; intro hge
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  rw [Array.getElem?_eq_getElem hlt] at h
  cases h
  exact Array.getElem_mem_toList hlt

private theorem array_all_iff {α : Type} {xs : Array α} {p : α → Bool} :
    xs.all p = true ↔ ∀ x ∈ xs.toList, p x = true := by
  rw [← Array.all_toList, List.all_eq_true]

private theorem array_any_iff {α : Type} {xs : Array α} {p : α → Bool} :
    xs.any p = true ↔ ∃ x ∈ xs.toList, p x = true := by
  rw [← Array.any_toList, List.any_eq_true]

private theorem array_contains_iff {α : Type} [BEq α] [LawfulBEq α] {xs : Array α} {a : α} :
    xs.contains a = true ↔ a ∈ xs.toList := by
  rw [Array.contains_iff_mem, Array.mem_def]

private theorem checkRoleFacts_sound {dm : DatatypeMap} {norm : NormResult} {cert : CBCert}
    {i : Interpretation dm}
    (hax : ∀ ax ∈ norm.axioms.toList, ax.holds norm.table i)
    (hall : ∀ idx, idx < cert.roleFacts.size → checkRoleFact norm cert idx = true) :
    ∀ (idx : Nat) (rf : RoleFact), cert.roleFacts[idx]? = some rf → rf.holds norm.table i := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro rf hrf
    have hlt : idx < cert.roleFacts.size := by
      apply Classical.byContradiction; intro hge
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrf; cases hrf
    have hchk := hall idx hlt
    unfold checkRoleFact at hchk
    rw [hrf] at hchk
    cases hj : rf.just with
    | refl =>
      simp only [hj, beq_iff_eq] at hchk
      intro x y hxy; rw [← hchk]; exact hxy
    | ax axIdx =>
      simp only [hj] at hchk
      cases hget : norm.axioms[axIdx]? with
      | none => rw [hget] at hchk; cases hchk
      | some ax =>
        rw [hget] at hchk
        cases ax with
        | roleSub r s =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          obtain ⟨hr, hs⟩ := hchk
          have hh := hax (.roleSub r s) (mem_toList_of_getElem? hget)
          rw [hr, hs] at hh
          exact hh
        | _ => cases hchk
    | trans f1 f2 =>
      simp only [hj, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hf1, hf2⟩, hrest⟩ := hchk
      cases h1 : cert.roleFacts[f1]? with
      | none => rw [h1] at hrest; cases hrest
      | some rf1 =>
        cases h2 : cert.roleFacts[f2]? with
        | none => rw [h1, h2] at hrest; cases hrest
        | some rf2 =>
          rw [h1, h2] at hrest
          simp only [Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨⟨he1, he2⟩, he3⟩ := hrest
          have hh1 := ih f1 hf1 rf1 h1
          have hh2 := ih f2 hf2 rf2 h2
          intro x y hxy
          rw [← he1] at hxy
          rw [← he3]
          exact hh2 x y (he2 ▸ hh1 x y hxy)

private theorem deliveredByAllPrems_sound {dm : DatatypeMap} {norm : NormResult} {cert : CBCert}
    {i : Interpretation dm}
    (hax : ∀ ax ∈ norm.axioms.toList, ax.holds norm.table i)
    (hroles : ∀ (idx : Nat) (rf : RoleFact), cert.roleFacts[idx]? = some rf → rf.holds norm.table i)
    {h r myRank : Nat} {allPrems : Array (Nat × Nat × Nat)} {ctxH : Array Nat}
    (hctxH : cert.contexts[h]? = some ctxH)
    (hsubIH : ∀ (idx : Nat) (sf : SubFact), cert.subFacts[idx]? = some sf → sf.rank < myRank →
      sf.holds norm.table cert.contexts i)
    {x y : i.Object} (hx : ctxHolds norm.table i x ctxH) (hry : rolePath i (norm.table.roleOf r) x y)
    {c : Nat} (hdel : deliveredByAllPrems norm cert h r myRank allPrems c = true) :
    classHolds i y (norm.table.exprOf c) := by
  unfold deliveredByAllPrems at hdel
  obtain ⟨⟨allAxIdx, subAllAIdx, rfIdx⟩, _, hp⟩ := array_any_iff.mp hdel
  rw [beq_iff_eq] at hp
  unfold checkAllPrem at hp
  dsimp only at hp
  cases hgetAx : norm.axioms[allAxIdx]? with
  | none => simp [hgetAx] at hp
  | some ax =>
    cases hgetSf : cert.subFacts[subAllAIdx]? with
    | none => simp [hgetAx, hgetSf] at hp
    | some sfA =>
      cases hgetRf : cert.roleFacts[rfIdx]? with
      | none => simp [hgetAx, hgetSf, hgetRf] at hp
      | some rf =>
        simp only [hgetAx, hgetSf, hgetRf] at hp
        cases ax with
        | allR a s d =>
          dsimp only at hp
          split at hp
          · rename_i hc
            have hdc : d = c := Option.some.inj hp
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨⟨hhA, hcA⟩, hrA⟩, hrr⟩, hrs⟩ := hc
            have haxH := hax (.allR a s d) (mem_toList_of_getElem? hgetAx)
            have hsfH := hsubIH subAllAIdx sfA hgetSf hrA ctxH (hhA.symm ▸ hctxH) x hx
            rw [hcA] at hsfH
            have hrfH := hroles rfIdx rf hgetRf x y (hrr.symm ▸ hry)
            rw [hrs] at hrfH
            rw [← hdc]
            exact haxH x hsfH y hrfH
          · cases hp
        | _ => cases hp

/-- Mutual rank-stratified soundness of all `SubFact`s and `LinkFact`s in a verified `CBCert`. -/
theorem checkCBSound_holds {dm : DatatypeMap} {norm : NormResult} {cert : CBCert}
    {numWorkers : Nat} {i : Interpretation dm}
    (hwf : norm.table.WF)
    (hax : ∀ ax ∈ norm.axioms.toList, ax.holds norm.table i)
    (hcheck : checkCBSound norm cert numWorkers = true) :
    (∀ (idx : Nat) (rf : RoleFact), cert.roleFacts[idx]? = some rf → rf.holds norm.table i) ∧
    (∀ (idx : Nat) (sf : SubFact), cert.subFacts[idx]? = some sf → sf.holds norm.table cert.contexts i) ∧
    (∀ (idx : Nat) (lf : LinkFact), cert.linkFacts[idx]? = some lf → lf.holds norm.table cert.contexts i) := by
  unfold checkCBSound at hcheck
  simp only [Bool.and_eq_true, allRangePar_iff] at hcheck
  obtain ⟨⟨hRoleAll, hSubAll⟩, hLinkAll⟩ := hcheck
  have hroles := checkRoleFacts_sound hax hRoleAll
  have hmut : ∀ (rk : Nat),
      (∀ (idx : Nat) (sf : SubFact), cert.subFacts[idx]? = some sf → sf.rank = rk →
        sf.holds norm.table cert.contexts i) ∧
      (∀ (idx : Nat) (lf : LinkFact), cert.linkFacts[idx]? = some lf → lf.rank = rk →
        lf.holds norm.table cert.contexts i) := by
    intro rk
    induction rk using Nat.strongRecOn with
    | ind rk ih =>
      have hsubLT : ∀ (idx : Nat) (sf : SubFact), cert.subFacts[idx]? = some sf → sf.rank < rk →
          sf.holds norm.table cert.contexts i :=
        fun idx sf hsf hlt => (ih sf.rank hlt).1 idx sf hsf rfl
      have hlinkLT : ∀ (idx : Nat) (lf : LinkFact), cert.linkFacts[idx]? = some lf → lf.rank < rk →
          lf.holds norm.table cert.contexts i :=
        fun idx lf hlf hlt => (ih lf.rank hlt).2 idx lf hlf rfl
      constructor
      · -- SubFact case
        intro idx sf hsf hrk ctxH hctxH x hx
        have hlt : idx < cert.subFacts.size := by
          apply Classical.byContradiction; intro hge
          rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsf; cases hsf
        have hchk := hSubAll idx hlt
        unfold checkSubFact at hchk
        rw [hsf] at hchk
        cases hj : sf.just with
        | inCtx pos =>
          simp only [hj, hctxH, beq_iff_eq] at hchk
          exact hx sf.c (mem_toList_of_getElem? hchk)
        | top =>
          simp only [hj, beq_iff_eq] at hchk
          rw [hchk, CBTable.exprOf_zero hwf]
          exact i.thingExt x
        | conj axIdx prems =>
          simp only [hj] at hchk
          cases hgetAx : norm.axioms[axIdx]? with
          | none => rw [hgetAx] at hchk; cases hchk
          | some ax =>
            rw [hgetAx] at hchk
            cases ax with
            | sub lhs rhs =>
              simp only [Bool.and_eq_true, beq_iff_eq, allRangeSeq_iff] at hchk
              obtain ⟨⟨hrhs, hsz⟩, hprems⟩ := hchk
              have haxH := hax (.sub lhs rhs) (mem_toList_of_getElem? hgetAx)
              rw [← hrhs]
              apply haxH x
              intro c hc
              obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem hc
              have hjlt' : j < lhs.size := by simpa using hjlt
              have hpj := hprems j (Nat.zero_le _) hjlt'
              have hlj : lhs[j]? = some lhs[j] := Array.getElem?_eq_getElem hjlt'
              have hjltP : j < prems.size := hsz.symm ▸ hjlt'
              have hpIdx : prems[j]? = some prems[j] := Array.getElem?_eq_getElem hjltP
              simp only [hlj, hpIdx] at hpj
              cases hgetP : cert.subFacts[prems[j]]? with
              | none => simp [hgetP] at hpj
              | some sfP =>
                simp only [hgetP, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpj
                obtain ⟨⟨hhP, hcP⟩, hrP⟩ := hpj
                have hhold := hsubLT prems[j] sfP hgetP (hrk ▸ hrP) ctxH (hhP.symm ▸ hctxH) x hx
                rw [hcP] at hhold
                exact hhold
            | _ => cases hchk
        | exElim axIdx linkIdx rfIdx subKIdx =>
          simp only [hj] at hchk
          cases hgetAx : norm.axioms[axIdx]? with
          | none => simp [hgetAx] at hchk
          | some ax =>
            cases hgetL : cert.linkFacts[linkIdx]? with
            | none => simp [hgetAx, hgetL] at hchk
            | some lf =>
              cases hgetRf : cert.roleFacts[rfIdx]? with
              | none => simp [hgetAx, hgetL, hgetRf] at hchk
              | some rf =>
                cases hgetSk : cert.subFacts[subKIdx]? with
                | none => simp [hgetAx, hgetL, hgetRf, hgetSk] at hchk
                | some sfK =>
                  simp only [hgetAx, hgetL, hgetRf, hgetSk] at hchk
                  cases ax with
                  | existL s a b =>
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                      Option.isSome_iff_exists] at hchk
                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb, hhl⟩, hrl⟩, hrr⟩, hrs⟩, hhk⟩, hca⟩, hrkK⟩, ⟨ctxK, hctxK⟩⟩ := hchk
                    have haxH := hax (.existL s a b) (mem_toList_of_getElem? hgetAx)
                    obtain ⟨y, hry, hyK⟩ :=
                      hlinkLT linkIdx lf hgetL (hrk ▸ hrl) ctxH ctxK (hhl.symm ▸ hctxH) hctxK x hx
                    have hsy := hroles rfIdx rf hgetRf x y (hrr.symm ▸ hry)
                    rw [hrs] at hsy
                    have hya := hsubLT subKIdx sfK hgetSk (hrk ▸ hrkK) ctxK (hhk.symm ▸ hctxK) y hyK
                    rw [hca] at hya
                    rw [← hb]
                    exact haxH x y hsy hya
                  | _ => cases hchk
        | invAll axIdx linkIdx rfIdx subKIdx =>
          simp only [hj] at hchk
          cases hgetAx : norm.axioms[axIdx]? with
          | none => simp [hgetAx] at hchk
          | some ax =>
            cases hgetL : cert.linkFacts[linkIdx]? with
            | none => simp [hgetAx, hgetL] at hchk
            | some lf =>
              cases hgetRf : cert.roleFacts[rfIdx]? with
              | none => simp [hgetAx, hgetL, hgetRf] at hchk
              | some rf =>
                cases hgetSk : cert.subFacts[subKIdx]? with
                | none => simp [hgetAx, hgetL, hgetRf, hgetSk] at hchk
                | some sfK =>
                  simp only [hgetAx, hgetL, hgetRf, hgetSk] at hchk
                  cases ax with
                  | allR a sInv b =>
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                      Option.isSome_iff_exists] at hchk
                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb, hhl⟩, hrl⟩, hrr⟩, hrs⟩, hhk⟩, hca⟩, hrkK⟩, ⟨ctxK, hctxK⟩⟩ := hchk
                    have haxH := hax (.allR a sInv b) (mem_toList_of_getElem? hgetAx)
                    obtain ⟨y, hry, hyK⟩ :=
                      hlinkLT linkIdx lf hgetL (hrk ▸ hrl) ctxH ctxK (hhl.symm ▸ hctxH) hctxK x hx
                    have hinv := hroles rfIdx rf hgetRf x y (hrr.symm ▸ hry)
                    rw [hrs, CBTable.roleOf_invRole hwf i sInv x y] at hinv
                    have hya := hsubLT subKIdx sfK hgetSk (hrk ▸ hrkK) ctxK (hhk.symm ▸ hctxK) y hyK
                    rw [hca] at hya
                    rw [← hb]
                    exact haxH y hya x hinv
                  | _ => cases hchk
        | botLink linkIdx subKBotIdx =>
          simp only [hj] at hchk
          cases hgetL : cert.linkFacts[linkIdx]? with
          | none => simp [hgetL] at hchk
          | some lf =>
            cases hgetSk : cert.subFacts[subKBotIdx]? with
            | none => simp [hgetL, hgetSk] at hchk
            | some sfK =>
              simp only [hgetL, hgetSk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                Option.isSome_iff_exists] at hchk
              obtain ⟨⟨⟨⟨⟨⟨hc1, hhl⟩, hrl⟩, hhk⟩, hk1⟩, hrkK⟩, ⟨ctxK, hctxK⟩⟩ := hchk
              obtain ⟨y, _, hyK⟩ :=
                hlinkLT linkIdx lf hgetL (hrk ▸ hrl) ctxH ctxK (hhl.symm ▸ hctxH) hctxK x hx
              have hyBot := hsubLT subKBotIdx sfK hgetSk (hrk ▸ hrkK) ctxK (hhk.symm ▸ hctxK) y hyK
              rw [hk1, CBTable.exprOf_one hwf] at hyBot
              exact absurd hyBot (i.nothingExt y)
        | reflAll reflAxIdx rfIdx allAxIdx subAIdx =>
          simp only [hj] at hchk
          cases hgetR : norm.axioms[reflAxIdx]? with
          | none => simp [hgetR] at hchk
          | some axR =>
            cases hgetRf : cert.roleFacts[rfIdx]? with
            | none => simp [hgetR, hgetRf] at hchk
            | some rf =>
              cases hgetA : norm.axioms[allAxIdx]? with
              | none => simp [hgetR, hgetRf, hgetA] at hchk
              | some axA =>
                cases hgetSf : cert.subFacts[subAIdx]? with
                | none => simp [hgetR, hgetRf, hgetA, hgetSf] at hchk
                | some sfA =>
                  simp only [hgetR, hgetRf, hgetA, hgetSf] at hchk
                  cases axR with
                  | roleRefl r0 =>
                    cases axA with
                    | allR a s b =>
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
                      obtain ⟨⟨⟨⟨⟨hb, hrr⟩, hrs⟩, hha⟩, hca⟩, hrA⟩ := hchk
                      have hrefl := hax (.roleRefl r0) (mem_toList_of_getElem? hgetR) x
                      have hsxx := hroles rfIdx rf hgetRf x x (hrr.symm ▸ hrefl)
                      rw [hrs] at hsxx
                      have hxa := hsubLT subAIdx sfA hgetSf (hrk ▸ hrA) ctxH (hha.symm ▸ hctxH) x hx
                      rw [hca] at hxa
                      have hallA := hax (.allR a s b) (mem_toList_of_getElem? hgetA)
                      rw [← hb]
                      exact hallA x hxa x hsxx
                    | _ => cases hchk
                  | _ => cases hchk
        | parentMerge maxAxIdx link1Idx rf1Idx subHBIdx subKAIdx link2Idx rf2Idx subK2BIdx subK2CIdx =>
          simp only [hj] at hchk
          cases hgetM : norm.axioms[maxAxIdx]? with
          | none => simp [hgetM] at hchk
          | some axM =>
            cases hgetL1 : cert.linkFacts[link1Idx]? with
            | none => simp [hgetM, hgetL1] at hchk
            | some l1 =>
              cases hgetRf1 : cert.roleFacts[rf1Idx]? with
              | none => simp [hgetM, hgetL1, hgetRf1] at hchk
              | some rf1 =>
                cases hgetHB : cert.subFacts[subHBIdx]? with
                | none => simp [hgetM, hgetL1, hgetRf1, hgetHB] at hchk
                | some sfHB =>
                  cases hgetKA : cert.subFacts[subKAIdx]? with
                  | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA] at hchk
                  | some sfKA =>
                    cases hgetL2 : cert.linkFacts[link2Idx]? with
                    | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2] at hchk
                    | some l2 =>
                      cases hgetRf2 : cert.roleFacts[rf2Idx]? with
                      | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2, hgetRf2] at hchk
                      | some rf2 =>
                        cases hgetK2B : cert.subFacts[subK2BIdx]? with
                        | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2, hgetRf2, hgetK2B] at hchk
                        | some sfK2B =>
                          cases hgetK2C : cert.subFacts[subK2CIdx]? with
                          | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2, hgetRf2, hgetK2B, hgetK2C] at hchk
                          | some sfK2C =>
                            simp only [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2, hgetRf2, hgetK2B, hgetK2C] at hchk
                            cases axM with
                            | maxOne a s b =>
                              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                                Option.isSome_iff_exists, and_assoc] at hchk
                              obtain ⟨hl1h, hl1r, hrf1r, hrf1s, hhbH, hhbC, hhbR,
                                hkaH, hkaC, hkaR, hl2h, hl2r, hrf2r, hrf2s,
                                hk2bH, hk2bC, hk2bR, hk2cH, hk2cC, hk2cR,
                                ⟨ctxK1, hctxK1⟩, ⟨ctxK2, hctxK2⟩⟩ := hchk
                              obtain ⟨y, hr1y, hyK1⟩ :=
                                hlinkLT link1Idx l1 hgetL1 (hrk ▸ hl1r) ctxH ctxK1 (hl1h.symm ▸ hctxH) hctxK1 x hx
                              have hsyx := hroles rf1Idx rf1 hgetRf1 x y (hrf1r.symm ▸ hr1y)
                              rw [hrf1s, CBTable.roleOf_invRole hwf i s x y] at hsyx
                              have hxb := hsubLT subHBIdx sfHB hgetHB (hrk ▸ hhbR) ctxH (hhbH.symm ▸ hctxH) x hx
                              rw [hhbC] at hxb
                              have hya := hsubLT subKAIdx sfKA hgetKA (hrk ▸ hkaR) ctxK1 (hkaH.symm ▸ hctxK1) y hyK1
                              rw [hkaC] at hya
                              obtain ⟨z, hr2z, hzK2⟩ :=
                                hlinkLT link2Idx l2 hgetL2 (hrk ▸ hl2r) ctxK1 ctxK2 (hl2h.symm ▸ hctxK1) hctxK2 y hyK1
                              have hsyz := hroles rf2Idx rf2 hgetRf2 y z (hrf2r.symm ▸ hr2z)
                              rw [hrf2s] at hsyz
                              have hzb := hsubLT subK2BIdx sfK2B hgetK2B (hrk ▸ hk2bR) ctxK2 (hk2bH.symm ▸ hctxK2) z hzK2
                              rw [hk2bC] at hzb
                              have hzc := hsubLT subK2CIdx sfK2C hgetK2C (hrk ▸ hk2cR) ctxK2 (hk2cH.symm ▸ hctxK2) z hzK2
                              rw [hk2cC] at hzc
                              have hmax := hax (.maxOne a s b) (mem_toList_of_getElem? hgetM)
                              have hxz : x = z := hmax y hya x z hsyx hxb hsyz hzb
                              exact hxz ▸ hzc
                            | _ => cases hchk
      · -- LinkFact case
        intro idx lf hlf hrk ctxH ctxK hctxH hctxK x hx
        have hlt : idx < cert.linkFacts.size := by
          apply Classical.byContradiction; intro hge
          rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hlf; cases hlf
        have hchk := hLinkAll idx hlt
        unfold checkLinkFact at hchk
        simp only [hlf, hctxK] at hchk
        cases hj : lf.just with
        | exIntro axIdx subAIdx allPrems =>
          simp only [hj] at hchk
          cases hgetAx : norm.axioms[axIdx]? with
          | none => simp [hgetAx] at hchk
          | some ax =>
            cases hgetSf : cert.subFacts[subAIdx]? with
            | none => simp [hgetAx, hgetSf] at hchk
            | some sfA =>
              simp only [hgetAx, hgetSf] at hchk
              cases ax with
              | existR a r b =>
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
                obtain ⟨⟨⟨⟨⟨hr, hha⟩, hca⟩, hrA⟩, _⟩, hmemAll⟩ := hchk
                have hxa := hsubLT subAIdx sfA hgetSf (hrk ▸ hrA) ctxH (hha.symm ▸ hctxH) x hx
                rw [hca] at hxa
                have haxH := hax (.existR a r b) (mem_toList_of_getElem? hgetAx)
                obtain ⟨y, hry, hyb⟩ := haxH x hxa
                rw [hr] at hry
                refine ⟨y, hry, fun c hc => ?_⟩
                have hcov := array_all_iff.mp hmemAll c hc
                simp only [Bool.or_eq_true, beq_iff_eq] at hcov
                rcases hcov with rfl | hdel
                · exact hyb
                · exact deliveredByAllPrems_sound hax hroles hctxH
                    (fun i' s' hs' hlt' => hsubLT i' s' hs' (hrk ▸ hlt')) hx hry hdel
              | _ => cases hchk
        | allProp prevLinkIdx allPrems =>
          simp only [hj] at hchk
          cases hgetPrev : cert.linkFacts[prevLinkIdx]? with
          | none => simp [hgetPrev] at hchk
          | some prevLf =>
            simp only [hgetPrev] at hchk
            cases hctx0 : cert.contexts[prevLf.k]? with
            | none => simp [hctx0] at hchk
            | some ctxK0 =>
              simp only [hctx0, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
              obtain ⟨⟨⟨⟨hhl, hrl⟩, hrkP⟩, _⟩, hmemAll⟩ := hchk
              obtain ⟨y, hry, hyK0⟩ :=
                hlinkLT prevLinkIdx prevLf hgetPrev (hrk ▸ hrkP) ctxH ctxK0 (hhl.symm ▸ hctxH) hctx0 x hx
              rw [hrl] at hry
              refine ⟨y, hry, fun c hc => ?_⟩
              have hcov := array_all_iff.mp hmemAll c hc
              simp only [Bool.or_eq_true] at hcov
              rcases hcov with hinc | hdel
              · exact hyK0 c (array_contains_iff.mp hinc)
              · exact deliveredByAllPrems_sound hax hroles hctxH
                  (fun i' s' hs' hlt' => hsubLT i' s' hs' (hrk ▸ hlt')) hx hry hdel
        | chainComp axIdx link1Idx rf1Idx link2Idx rf2Idx =>
          simp only [hj] at hchk
          cases hgetAx : norm.axioms[axIdx]? with
          | none => simp [hgetAx] at hchk
          | some ax =>
            cases hgetL1 : cert.linkFacts[link1Idx]? with
            | none => simp [hgetAx, hgetL1] at hchk
            | some l1 =>
              cases hgetRf1 : cert.roleFacts[rf1Idx]? with
              | none => simp [hgetAx, hgetL1, hgetRf1] at hchk
              | some rf1 =>
                cases hgetL2 : cert.linkFacts[link2Idx]? with
                | none => simp [hgetAx, hgetL1, hgetRf1, hgetL2] at hchk
                | some l2 =>
                  cases hgetRf2 : cert.roleFacts[rf2Idx]? with
                  | none => simp [hgetAx, hgetL1, hgetRf1, hgetL2, hgetRf2] at hchk
                  | some rf2 =>
                    simp only [hgetAx, hgetL1, hgetRf1, hgetL2, hgetRf2] at hchk
                    cases ax with
                    | roleChain s1 s2 s =>
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                        Option.isSome_iff_exists] at hchk
                      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hl1h⟩, hr1⟩, hrf1r⟩, hrf1s⟩, hl2h⟩, hl2k⟩, hr2⟩, hrf2r⟩, hrf2s⟩,
                        ⟨ctxK1, hctxK1⟩⟩ := hchk
                      obtain ⟨y, hr1y, hyK1⟩ :=
                        hlinkLT link1Idx l1 hgetL1 (hrk ▸ hr1) ctxH ctxK1 (hl1h.symm ▸ hctxH) hctxK1 x hx
                      obtain ⟨z, hr2z, hzK2⟩ :=
                        hlinkLT link2Idx l2 hgetL2 (hrk ▸ hr2) ctxK1 ctxK (hl2h.symm ▸ hctxK1) (hl2k.symm ▸ hctxK) y hyK1
                      have hs1y := hroles rf1Idx rf1 hgetRf1 x y (hrf1r.symm ▸ hr1y)
                      rw [hrf1s] at hs1y
                      have hs2z := hroles rf2Idx rf2 hgetRf2 y z (hrf2r.symm ▸ hr2z)
                      rw [hrf2s] at hs2z
                      have haxH := hax (.roleChain s1 s2 s) (mem_toList_of_getElem? hgetAx)
                      exact ⟨z, hs ▸ haxH x y z hs1y hs2z, hzK2⟩
                    | _ => cases hchk
        | reflLink reflAxIdx rfIdx =>
          simp only [hj] at hchk
          cases hgetR : norm.axioms[reflAxIdx]? with
          | none => simp [hgetR] at hchk
          | some axR =>
            cases hgetRf : cert.roleFacts[rfIdx]? with
            | none => simp [hgetR, hgetRf] at hchk
            | some rf =>
              simp only [hgetR, hgetRf] at hchk
              cases axR with
              | roleRefl r0 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                obtain ⟨⟨hk, hrr⟩, hrs⟩ := hchk
                have hrefl := hax (.roleRefl r0) (mem_toList_of_getElem? hgetR) x
                have hrx := hroles rfIdx rf hgetRf x x (hrr.symm ▸ hrefl)
                rw [hrs] at hrx
                have heqCtx : ctxK = ctxH := by
                  rw [hk] at hctxK; rw [hctxK] at hctxH; exact Option.some.inj hctxH
                exact ⟨x, hrx, heqCtx ▸ hx⟩
              | _ => cases hchk
        | siblingMerge maxAxIdx subAIdx link1Idx rf1Idx subK1BIdx link2Idx rf2Idx subK2BIdx =>
          simp only [hj] at hchk
          cases hgetM : norm.axioms[maxAxIdx]? with
          | none => simp [hgetM] at hchk
          | some axM =>
            cases hgetA : cert.subFacts[subAIdx]? with
            | none => simp [hgetM, hgetA] at hchk
            | some sfA =>
              cases hgetL1 : cert.linkFacts[link1Idx]? with
              | none => simp [hgetM, hgetA, hgetL1] at hchk
              | some l1 =>
                cases hgetRf1 : cert.roleFacts[rf1Idx]? with
                | none => simp [hgetM, hgetA, hgetL1, hgetRf1] at hchk
                | some rf1 =>
                  cases hgetK1B : cert.subFacts[subK1BIdx]? with
                  | none => simp [hgetM, hgetA, hgetL1, hgetRf1, hgetK1B] at hchk
                  | some sfK1B =>
                    cases hgetL2 : cert.linkFacts[link2Idx]? with
                    | none => simp [hgetM, hgetA, hgetL1, hgetRf1, hgetK1B, hgetL2] at hchk
                    | some l2 =>
                      cases hgetRf2 : cert.roleFacts[rf2Idx]? with
                      | none => simp [hgetM, hgetA, hgetL1, hgetRf1, hgetK1B, hgetL2, hgetRf2] at hchk
                      | some rf2 =>
                        cases hgetK2B : cert.subFacts[subK2BIdx]? with
                        | none => simp [hgetM, hgetA, hgetL1, hgetRf1, hgetK1B, hgetL2, hgetRf2, hgetK2B] at hchk
                        | some sfK2B =>
                          simp only [hgetM, hgetA, hgetL1, hgetRf1, hgetK1B, hgetL2, hgetRf2, hgetK2B] at hchk
                          cases axM with
                          | maxOne a s b =>
                            cases hctx1 : cert.contexts[l1.k]? with
                            | none => simp [hctx1] at hchk
                            | some ctxK1 =>
                              cases hctx2 : cert.contexts[l2.k]? with
                              | none => simp [hctx1, hctx2] at hchk
                              | some ctxK2 =>
                                simp only [hctx1, hctx2, Bool.and_eq_true, beq_iff_eq,
                                  decide_eq_true_eq, and_assoc] at hchk
                                obtain ⟨hha, hca, hra, hl1h, hl1r, hl1rk, hrf1r, hrf1s,
                                  hk1H, hk1C, hk1R, hl2h, hl2rk, hrf2r, hrf2s,
                                  hk2H, hk2C, hk2R, hcov⟩ := hchk
                                have hxa := hsubLT subAIdx sfA hgetA (hrk ▸ hra) ctxH (hha.symm ▸ hctxH) x hx
                                rw [hca] at hxa
                                obtain ⟨y1, hr1y1, hy1K1⟩ :=
                                  hlinkLT link1Idx l1 hgetL1 (hrk ▸ hl1rk) ctxH ctxK1 (hl1h.symm ▸ hctxH) hctx1 x hx
                                have hsy1 := hroles rf1Idx rf1 hgetRf1 x y1 (hrf1r.symm ▸ hr1y1)
                                rw [hrf1s] at hsy1
                                have hy1b := hsubLT subK1BIdx sfK1B hgetK1B (hrk ▸ hk1R) ctxK1 (hk1H.symm ▸ hctx1) y1 hy1K1
                                rw [hk1C] at hy1b
                                obtain ⟨y2, hr2y2, hy2K2⟩ :=
                                  hlinkLT link2Idx l2 hgetL2 (hrk ▸ hl2rk) ctxH ctxK2 (hl2h.symm ▸ hctxH) hctx2 x hx
                                have hsy2 := hroles rf2Idx rf2 hgetRf2 x y2 (hrf2r.symm ▸ hr2y2)
                                rw [hrf2s] at hsy2
                                have hy2b := hsubLT subK2BIdx sfK2B hgetK2B (hrk ▸ hk2R) ctxK2 (hk2H.symm ▸ hctx2) y2 hy2K2
                                rw [hk2C] at hy2b
                                have hmax := hax (.maxOne a s b) (mem_toList_of_getElem? hgetM)
                                have heqY : y1 = y2 := hmax x hxa y1 y2 hsy1 hy1b hsy2 hy2b
                                refine ⟨y1, hl1r ▸ hr1y1, fun c hc => ?_⟩
                                have hmem := array_all_iff.mp hcov c hc
                                simp only [Bool.or_eq_true] at hmem
                                rcases hmem with h1 | h2
                                · exact hy1K1 c (array_contains_iff.mp h1)
                                · exact heqY ▸ hy2K2 c (array_contains_iff.mp h2)
                          | _ => cases hchk
        | parentInv maxAxIdx link1Idx rf1Idx subHBIdx subKAIdx link2Idx rf2Idx subK2BIdx =>
          simp only [hj] at hchk
          cases hgetM : norm.axioms[maxAxIdx]? with
          | none => simp [hgetM] at hchk
          | some axM =>
            cases hgetL1 : cert.linkFacts[link1Idx]? with
            | none => simp [hgetM, hgetL1] at hchk
            | some l1 =>
              cases hgetRf1 : cert.roleFacts[rf1Idx]? with
              | none => simp [hgetM, hgetL1, hgetRf1] at hchk
              | some rf1 =>
                cases hgetHB : cert.subFacts[subHBIdx]? with
                | none => simp [hgetM, hgetL1, hgetRf1, hgetHB] at hchk
                | some sfHB =>
                  cases hgetKA : cert.subFacts[subKAIdx]? with
                  | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA] at hchk
                  | some sfKA =>
                    cases hgetL2 : cert.linkFacts[link2Idx]? with
                    | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2] at hchk
                    | some l2 =>
                      cases hgetRf2 : cert.roleFacts[rf2Idx]? with
                      | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2, hgetRf2] at hchk
                      | some rf2 =>
                        cases hgetK2B : cert.subFacts[subK2BIdx]? with
                        | none => simp [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2, hgetRf2, hgetK2B] at hchk
                        | some sfK2B =>
                          simp only [hgetM, hgetL1, hgetRf1, hgetHB, hgetKA, hgetL2, hgetRf2, hgetK2B] at hchk
                          cases axM with
                          | maxOne a s b =>
                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                              Option.isSome_iff_exists, and_assoc] at hchk
                            obtain ⟨hl1h, hl1k, hl1r, hrf1r, hrf1s, hhbH, hhbC, hhbR,
                              hkaH, hkaC, hkaR, hl2h, hrl, hl2r, hrf2r, hrf2s,
                              hk2bH, hk2bC, hk2bR, ⟨ctxK2, hctxK2⟩⟩ := hchk
                            obtain ⟨y, hr1y, hyK⟩ :=
                              hlinkLT link1Idx l1 hgetL1 (hrk ▸ hl1r) ctxH ctxK (hl1h.symm ▸ hctxH) (hl1k.symm ▸ hctxK) x hx
                            have hsyx := hroles rf1Idx rf1 hgetRf1 x y (hrf1r.symm ▸ hr1y)
                            rw [hrf1s, CBTable.roleOf_invRole hwf i s x y] at hsyx
                            have hxb := hsubLT subHBIdx sfHB hgetHB (hrk ▸ hhbR) ctxH (hhbH.symm ▸ hctxH) x hx
                            rw [hhbC] at hxb
                            have hya := hsubLT subKAIdx sfKA hgetKA (hrk ▸ hkaR) ctxK (hkaH.symm ▸ hl1k.symm ▸ hctxK) y hyK
                            rw [hkaC] at hya
                            obtain ⟨z, hr2z, hzK2⟩ :=
                              hlinkLT link2Idx l2 hgetL2 (hrk ▸ hl2r) ctxK ctxK2 (hl2h.symm ▸ hl1k.symm ▸ hctxK) hctxK2 y hyK
                            have hsyz := hroles rf2Idx rf2 hgetRf2 y z (hrf2r.symm ▸ hr2z)
                            rw [hrf2s] at hsyz
                            have hzb := hsubLT subK2BIdx sfK2B hgetK2B (hrk ▸ hk2bR) ctxK2 (hk2bH.symm ▸ hctxK2) z hzK2
                            rw [hk2bC] at hzb
                            have hmax := hax (.maxOne a s b) (mem_toList_of_getElem? hgetM)
                            have hxz : x = z := hmax y hya x z hsyx hxb hsyz hzb
                            rw [← hxz] at hr2z
                            have hinv : rolePath i (norm.table.roleOf (invRole l2.r)) x y :=
                              (CBTable.roleOf_invRole hwf i l2.r x y).mpr hr2z
                            rw [hrl] at hinv
                            exact ⟨y, hinv, hyK⟩
                          | _ => cases hchk
  exact ⟨hroles,
         fun idx sf hsf => (hmut sf.rank).1 idx sf hsf rfl,
         fun idx lf hlf => (hmut lf.rank).2 idx lf hlf rfl⟩

/-! ### 4. Fast Worklist Saturator (`saturateHornSHI`) -/

private def insertSortedUnique (xs : Array Nat) (v : Nat) : Array Nat := Id.run do
  let n := xs.size
  let mut lo : Nat := 0
  let mut hi : Nat := n
  while lo < hi do
    let mid := (lo + hi) / 2
    let x := xs[mid]!
    if x == v then return xs
    else if x < v then lo := mid + 1
    else hi := mid
  let mut out : Array Nat := Array.mkEmpty (n + 1)
  for i in [0:lo] do
    out := out.push xs[i]!
  out := out.push v
  for i in [lo:n] do
    out := out.push xs[i]!
  return out

private def mergeSortedUnique (xs : Array Nat) (ys : Array Nat) : Array Nat := Id.run do
  let nx := xs.size
  let ny := ys.size
  if ny == 0 then return xs
  if nx == 0 then return ys
  let mut out : Array Nat := Array.mkEmpty (nx + ny)
  let mut i : Nat := 0
  let mut j : Nat := 0
  while i < nx && j < ny do
    let x := xs[i]!
    let y := ys[j]!
    if x < y then
      out := out.push x; i := i + 1
    else if y < x then
      out := out.push y; j := j + 1
    else
      out := out.push x; i := i + 1; j := j + 1
  while i < nx do
    out := out.push xs[i]!; i := i + 1
  while j < ny do
    out := out.push ys[j]!; j := j + 1
  return out

/-- Fast per-context role/functional link indices for `saturateHornSHI`.
    Read-only during `addSub`; destructured in `addLink` to guarantee RC=1 in-place updates. -/
private structure LinkIdx where
  inLinkRoles : Array (Array Nat) := #[]
  outLinkRoles : Array (Array Nat) := #[]
  inMaxLinks : Array (Array (Nat × Nat × Nat)) := #[]
  inLinksByFuncS : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))) := #[]
  outLinksByFuncS : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))) := #[]

private def LinkIdx.pushCtx (li : LinkIdx) : LinkIdx :=
  let ⟨ilr, olr, iml, ibf, obf⟩ := li
  ⟨ilr.push #[], olr.push #[], iml.push #[], ibf.push {}, obf.push {}⟩

set_option maxHeartbeats 800000 in
/-- Worklist-driven Horn-$\mathcal{SHI}$ consequence-based saturator producing a
    rank-stratified `CBCert` suitable for kernel verification via `checkCBSound`.
    Uses:
    - global indexing of `owl:Thing ⊑ ∀s.d` (`ObjectPropertyRange`) so range axioms
      are never duplicated per context,
    - per-context role-indexed `ctxAlls` for non-`Thing` universals,
    - two-stage scheduling (class-hierarchy saturation before existential expansion)
      plus subsumption-aware filtering (`!(ctxSubIdx[k]).contains d`) to avoid
      allocating semantically redundant contexts,
    - configurable `maxContexts`, `maxCtxSize`, and `maxLinks` caps so lower-bound
      saturation is always fast and bounded even on cyclic non-Horn ontologies. -/
def saturateHornSHI (norm : NormResult)
    (maxContexts : Nat := 4096) (maxCtxSize : Nat := 10) (maxLinks : Nat := 32768) : CBCert := Id.run do
  let nCls := norm.table.classes.size
  let nRoles := norm.table.roles.size

  -- 1. Index normalized Horn axioms in O(|O|)
  let mut unarySubs : Array (Array (Nat × Nat)) := Array.replicate nCls #[]
  let mut binConjWatch : Array (Array (Nat × Nat × Nat × Bool)) := Array.replicate nCls #[]
  let mut multiConjWatch : Array (Array Nat) := Array.replicate nCls #[]
  let mut conjWatch : Array (Array Nat) := Array.replicate nCls #[]
  let mut emptySubs : Array (Nat × Nat) := #[]
  let mut exRightByA : Array (Array (Nat × Nat × Nat)) := Array.replicate nCls #[]
  let mut exLeftByA : Array (Array (Nat × Nat × Nat)) := Array.replicate nCls #[]
  let mut allRightByA : Array (Array (Nat × Nat × Nat)) := Array.replicate nCls #[]
  let mut globalAllByRole : Array (Array (Nat × Nat)) := Array.replicate nRoles #[]
  let mut maxOneByA : Array (Array (Nat × Nat × Nat)) := Array.replicate nCls #[]
  let mut globalMaxByRole : Array (Array (Nat × Nat)) := Array.replicate nRoles #[]
  let mut hasMaxOneOnRole : Array Bool := Array.replicate nRoles false
  let mut isMaxFiller : Array Bool := Array.replicate nCls false
  let mut hasMaxOne : Bool := false
  let mut directRoleSub : Array (Array (Nat × Nat)) := Array.replicate nRoles #[]
  let mut rawChains : Array (Nat × Nat × Nat × Nat) := #[]
  let mut reflRoleAxs : Array (Nat × Nat) := #[]

  for axIdx in [0:norm.axioms.size] do
    match norm.axioms[axIdx]! with
    | .sub lhs rhs =>
      if lhs.size == 0 then
        emptySubs := emptySubs.push (axIdx, rhs)
      else if lhs.size == 1 then
        let a := lhs[0]!
        if a < nCls then unarySubs := unarySubs.modify a (·.push (axIdx, rhs))
      else if lhs.size == 2 then
        let a0 := lhs[0]!; let a1 := lhs[1]!
        if a0 < nCls then
          conjWatch := conjWatch.modify a0 (·.push axIdx)
          binConjWatch := binConjWatch.modify a0 (·.push (axIdx, a1, rhs, true))
        if a1 < nCls then
          conjWatch := conjWatch.modify a1 (·.push axIdx)
          if a1 != a0 then
            binConjWatch := binConjWatch.modify a1 (·.push (axIdx, a0, rhs, false))
      else
        for a in lhs do
          if a < nCls then
            conjWatch := conjWatch.modify a (·.push axIdx)
            multiConjWatch := multiConjWatch.modify a (·.push axIdx)
    | .existR a r b =>
      if a < nCls then exRightByA := exRightByA.modify a (·.push (axIdx, r, b))
    | .existL s a b =>
      if a < nCls then exLeftByA := exLeftByA.modify a (·.push (axIdx, s, b))
    | .allR a s d =>
      if a == 0 then
        if s < nRoles then globalAllByRole := globalAllByRole.modify s (·.push (axIdx, d))
      else if a < nCls then
        allRightByA := allRightByA.modify a (·.push (axIdx, s, d))
    | .roleSub r s =>
      if r < nRoles && s < nRoles then
        directRoleSub := directRoleSub.modify r (·.push (s, axIdx))
    | .roleChain s1 s2 s =>
      if s1 < nRoles && s2 < nRoles && s < nRoles then
        rawChains := rawChains.push (axIdx, s1, s2, s)
    | .roleRefl r =>
      if r < nRoles then reflRoleAxs := reflRoleAxs.push (axIdx, r)
    | .maxOne a s b =>
      if s < nRoles && b < nCls then
        hasMaxOne := true
        hasMaxOneOnRole := hasMaxOneOnRole.set! s true
        isMaxFiller := isMaxFiller.set! b true
        if a == 0 then
          globalMaxByRole := globalMaxByRole.modify s (·.push (axIdx, b))
        else if a < nCls then
          maxOneByA := maxOneByA.modify a (·.push (axIdx, s, b))

  -- Conjunction-gated lazy universal targets: auxiliary `∃r.A` expressions that ONLY
  -- appear as conjuncts in multi-premise `sub lhs rhs` axioms (never unary/existR/exLeft/allR/maxOne).
  -- Pushing such `d` into a target context `k` is deferred until all sibling conjuncts of
  -- some `ax ∈ conjWatch[d]` are already derived in `k`, preventing exponential context splitting
  -- from inverse definitions (`C ≡ B ⊓ ∃r⁻.A`) while staying 100% complete.
  let mut lazyAllTarget : Array Bool := Array.replicate nCls false
  let mut allRolesForD : Array (Array Nat) := Array.replicate nCls #[]
  for ax in norm.axioms do
    if let .allR _ s d := ax then
      if d < nCls && s < nRoles then
        if !(allRolesForD[d]!).contains s then
          allRolesForD := allRolesForD.modify d (·.push s)
  for d in [2:nCls] do
    if !(allRolesForD[d]!).isEmpty && !(conjWatch[d]!).isEmpty &&
        (unarySubs[d]!).isEmpty && (exRightByA[d]!).isEmpty &&
        (exLeftByA[d]!).isEmpty && (allRightByA[d]!).isEmpty &&
        (maxOneByA[d]!).isEmpty && !isMaxFiller[d]! then
      match norm.table.classes[d]? with
      | some (.objectSome _ _) | some (.objectMin 1 _ _) =>
        lazyAllTarget := lazyAllTarget.set! d true
      | _ => pure ()
  let mut lazyCoConjRoles : Array (Array Nat) := Array.replicate nCls #[]
  for d in [2:nCls] do
    if lazyAllTarget[d]! then
      let rolesD := allRolesForD[d]!
      for axIdx in conjWatch[d]! do
        if let .sub lhs _ := norm.axioms[axIdx]! then
          for b in lhs do
            if b != d && b < nCls then
              for s in rolesD do
                if !(lazyCoConjRoles[b]!).contains s then
                  lazyCoConjRoles := lazyCoConjRoles.modify b (·.push s)

  let isLazyUsefulAt := fun (kKnown : Std.HashMap Nat Nat) (d : Nat) =>
    if d >= nCls || !lazyAllTarget[d]! then true
    else
      (conjWatch[d]!).any fun axIdx =>
        match norm.axioms[axIdx]! with
        | .sub lhs rhs =>
          !kKnown.contains rhs &&
          lhs.all fun a => a == d || kKnown.contains a
        | _ => false

  -- 2. Compute reflexive-transitive role hierarchy closure with justifications
  let mut roleFacts : Array RoleFact := #[]
  let mut roleFactMap : Std.HashMap (Nat × Nat) Nat := {}
  let mut roleSups : Array (Array (Nat × Nat)) := Array.replicate nRoles #[]

  for r in [0:nRoles] do
    let reflIdx := roleFacts.size
    roleFacts := roleFacts.push { r := r, s := r, just := .refl }
    roleFactMap := roleFactMap.insert (r, r) reflIdx
    roleSups := roleSups.modify r (·.push (r, reflIdx))

  for r in [0:nRoles] do
    let mut visited : Std.HashSet Nat := ({} : Std.HashSet Nat).insert r
    let mut bfsQueue : Array (Nat × Nat) := #[(r, roleFactMap.getD (r, r) 0)]
    let mut qHead : Nat := 0
    while qHead < bfsQueue.size do
      let (cur, curRfIdx) := bfsQueue[qHead]!
      qHead := qHead + 1
      for (nxt, axIdx) in directRoleSub[cur]! do
        if !visited.contains nxt then
          visited := visited.insert nxt
          let newRfIdx ← do
            match roleFactMap[(r, nxt)]? with
            | some existing => pure existing
            | none =>
              let directIdx ← do
                match roleFactMap[(cur, nxt)]? with
                | some di => pure di
                | none =>
                  let di := roleFacts.size
                  roleFacts := roleFacts.push { r := cur, s := nxt, just := .ax axIdx }
                  roleFactMap := roleFactMap.insert (cur, nxt) di
                  roleSups := roleSups.modify cur (·.push (nxt, di))
                  pure di
              if cur == r then pure directIdx
              else
                let ti := roleFacts.size
                roleFacts := roleFacts.push { r := r, s := nxt, just := .trans curRfIdx directIdx }
                roleFactMap := roleFactMap.insert (r, nxt) ti
                roleSups := roleSups.modify r (·.push (nxt, ti))
                pure ti
          bfsQueue := bfsQueue.push (nxt, newRfIdx)

  -- Map each reflexive-entailed role `s` to one witness `(reflAxIdx, rfIdx)`
  let mut reflSupWitness : Std.HashMap Nat (Nat × Nat) := {}
  for (reflAxIdx, r0) in reflRoleAxs do
    for (s, rfIdx) in roleSups[r0]! do
      if !reflSupWitness.contains s then
        reflSupWitness := reflSupWitness.insert s (reflAxIdx, rfIdx)

  -- Pre-collect global universals that trigger on reflexive roles
  let mut globalReflD : Array (Nat × Nat × Nat × Nat) := #[]  -- `(reflAxIdx, rfIdx, allAxIdx, d)`
  for (s, (reflAxIdx, rfIdx)) in reflSupWitness.toList do
    if s < nRoles then
      for (allAxIdx, d) in globalAllByRole[s]! do
        globalReflD := globalReflD.push (reflAxIdx, rfIdx, allAxIdx, d)

  -- Precompute reverse role hierarchy `roleSubs[s]` (`r ⊑* s`) and `usefulChainTarget`
  -- (roles that can actually trigger `existL`/`allR`/`maxOne` directly or via another chain).
  let mut roleSubs : Array (Array (Nat × Nat)) := Array.replicate nRoles #[]
  let mut hasMaxOneSubRole : Array Bool := Array.replicate nRoles false
  for r in [0:nRoles] do
    for (s, rfIdx) in roleSups[r]! do
      if s < nRoles then
        roleSubs := roleSubs.modify s (·.push (r, rfIdx))
        if hasMaxOneOnRole[s]! then
          hasMaxOneSubRole := hasMaxOneSubRole.set! r true

  -- Populate `chainsByS1`/`chainsByS2`, skipping pure transitivity `s ∘ s ⊑ s` when `s` is not
  -- constrained by `maxOne` (handled linearly by `expandTransAll` + `expandTransExistL` in Normalize).
  let mut chainsByS1 : Array (Array (Nat × Nat × Nat)) := Array.replicate nRoles #[]
  let mut chainsByS2 : Array (Array (Nat × Nat × Nat)) := Array.replicate nRoles #[]
  for (axIdx, s1, s2, s) in rawChains do
    let isPureTrans := s1 == s && s2 == s && !hasMaxOneSubRole[s]!
    if !isPureTrans then
      chainsByS1 := chainsByS1.modify s1 (·.push (axIdx, s2, s))
      chainsByS2 := chainsByS2.modify s2 (·.push (axIdx, s1, s))

  let mut directlyConsumed : Array Bool := Array.replicate nRoles false
  for ax in norm.axioms do
    match ax with
    | .existL r _ _ => if r < nRoles then directlyConsumed := directlyConsumed.set! r true
    | .allR _ r _ =>
      if r < nRoles then directlyConsumed := directlyConsumed.set! r true
      let ri := invRole r
      if ri < nRoles then directlyConsumed := directlyConsumed.set! ri true
    | .maxOne _ r _ =>
      if r < nRoles then directlyConsumed := directlyConsumed.set! r true
      let ri := invRole r
      if ri < nRoles then directlyConsumed := directlyConsumed.set! ri true
    | _ => pure ()
  let mut usefulRole : Array Bool := Array.replicate nRoles false
  for r in [0:nRoles] do
    if (roleSups[r]!).any (fun (s, _) => s < nRoles && directlyConsumed[s]!) then
      usefulRole := usefulRole.set! r true
  let mut uChanged := true
  while uChanged do
    uChanged := false
    for s1 in [0:nRoles] do
      for (_, s2, s) in chainsByS1[s1]! do
        if s < nRoles && usefulRole[s]! then
          for (r1, _) in roleSubs[s1]! do
            if !usefulRole[r1]! then
              usefulRole := usefulRole.set! r1 true
              uChanged := true
          if s2 < nRoles then
            for (r2, _) in roleSubs[s2]! do
              if !usefulRole[r2]! then
                usefulRole := usefulRole.set! r2 true
                uChanged := true

  -- 3. Context table and worklist state
  let mut contexts : Array (Array Nat) := #[]
  let mut ctxMap : Std.HashMap (Array Nat) Nat := {}
  let mut subFacts : Array SubFact := #[]
  let mut linkFacts : Array LinkFact := #[]

  -- Per-context derived facts: `ctxSubIdx[h][c] = sfIdx`
  let mut ctxSubIdx : Array (Std.HashMap Nat Nat) := #[]
  let mut ctxSubList : Array (Array (Nat × Nat)) := #[]  -- `(c, sfIdx)`
  let mut ctxTopIdx : Array Nat := #[]                   -- `sfIdx` of `(h, 0)` (rank 0)
  -- Per-context active non-`Thing` universals indexed by role `s`: `(allAxIdx, sfIdx, d)`
  let mut ctxAlls : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))) := #[]
  -- Per-context active `existL` triggers indexed by role `s`: `(exLeftAxIdx, sfIdx, b)`
  let mut ctxExLeft : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))) := #[]
  -- Per-context active non-`Thing` `maxOne` axioms indexed by role `s`: `(maxAxIdx, sfIdx, b)`
  let mut ctxMaxOnes : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))) := #[]
  -- Outgoing/incoming links: `(r, k, linkIdx)` / `(h, r, linkIdx)` and subsuming-role dedup
  let mut outLinks : Array (Array (Nat × Nat × Nat)) := #[]
  let mut inLinks : Array (Array (Nat × Nat × Nat)) := #[]
  let mut outLinksByR : Array (Std.HashMap Nat (Array (Nat × Nat))) := #[]
  let mut inLinksByR : Array (Std.HashMap Nat (Array (Nat × Nat))) := #[]
  let mut linkIdx : LinkIdx := {}
  let mut linkSet : Std.HashSet (Nat × Nat × Nat) := {}
  let mut linkRolesHK : Std.HashMap (Nat × Nat) (Array Nat) := {}
  let mut supersededLink : Array Bool := #[]
  -- Canonical maximal merged witness per `(h, s, b)` for `siblingMerge` (linear O(m) instead of O(2^m)):
  -- stores `(repR, repRfIdx, repK, repLIdx, repSfKB)` and distinct active roles `(r, rfIdx, latestLIdx, sfKB)`.
  let mut maxRep : Std.HashMap (Nat × Nat × Nat) (Nat × Nat × Nat × Nat × Nat) := {}
  let mut maxRoles : Std.HashMap (Nat × Nat × Nat) (Array (Nat × Nat × Nat × Nat)) := {}

  -- Separate queues: `subQueue` -> `linkQueue` -> `exQueue` -> `allProp` (`pendingAllLinks`/`allPropQueue`/`lazyWakeQueue`) -> `chainHead`.
  -- Deferring universal strengthening until after `exQueue` + `linkQueue` saturate singleton contexts
  -- eliminates redundant context splitting when a target already entails the pushed universals.
  let mut subQueue : Array Nat := #[]
  let mut subHead : Nat := 0
  let mut pendingAllLinks : Array Nat := #[]
  let mut allPropQueue : Array (Nat × Nat) := #[]
  let mut allPropInQ : Std.HashSet (Nat × Nat) := {}
  let mut lazyWakeQueue : Array Nat := #[]
  let mut lazyWakeInQ : Std.HashSet Nat := {}
  let mut exQueue : Array Nat := #[]
  let mut exHead : Nat := 0
  let mut linkQueue : Array Nat := #[]
  let mut linkHead : Nat := 0
  let mut chainHead : Nat := 0

  let addSub := fun (h c rank : Nat) (just : SubJust)
      (subFacts : Array SubFact) (ctxSubIdx : Array (Std.HashMap Nat Nat))
      (ctxSubList : Array (Array (Nat × Nat))) (subQueue exQueue : Array Nat) =>
    if (ctxSubIdx[h]!).contains c then
      (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue)
    else
      let sfIdx := subFacts.size
      let subFacts' := subFacts.push { h := h, c := c, rank := rank, just := just }
      let ctxSubIdx' := ctxSubIdx.modify h (·.insert c sfIdx)
      let ctxSubList' := ctxSubList.modify h (·.push (c, sfIdx))
      let subQueue' := subQueue.push sfIdx
      let exQueue' := if c < nCls && !(exRightByA[c]!).isEmpty then exQueue.push sfIdx else exQueue
      (subFacts', ctxSubIdx', ctxSubList', subQueue', exQueue')

  let addLink := fun (h r k rank : Nat) (just : LinkJust)
      (linkFacts : Array LinkFact) (outLinks inLinks : Array (Array (Nat × Nat × Nat)))
      (outLinksByR inLinksByR : Array (Std.HashMap Nat (Array (Nat × Nat))))
      (linkSet : Std.HashSet (Nat × Nat × Nat))
      (linkRolesHK : Std.HashMap (Nat × Nat) (Array Nat))
      (linkQueue : Array Nat) (linkIdx : LinkIdx) =>
    if linkFacts.size >= maxLinks || linkSet.contains (h, r, k) then
      (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx)
    else
      let existing := linkRolesHK.getD (h, k) #[]
      if existing.any (fun r0 => roleFactMap.contains (r0, r)) then
        (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx)
      else
        let ⟨inLinkRoles, outLinkRoles, inMaxLinks, inLinksByFuncS, outLinksByFuncS⟩ := linkIdx
        let lIdx := linkFacts.size
        let linkFacts' := linkFacts.push { h := h, r := r, k := k, rank := rank, just := just }
        let outLinks' := outLinks.modify h (·.push (r, k, lIdx))
        let inLinks' := inLinks.modify k (·.push (h, r, lIdx))
        let isNewOutR := !(outLinksByR[h]!).contains r
        let isNewInR := !(inLinksByR[k]!).contains r
        let outLinksByR' := outLinksByR.modify h fun m => m.alter r (fun o => some ((o.getD #[]).push (k, lIdx)))
        let inLinksByR' := inLinksByR.modify k fun m => m.alter r (fun o => some ((o.getD #[]).push (h, lIdx)))
        let outLinkRoles' := if isNewOutR then outLinkRoles.modify h (·.push r) else outLinkRoles
        let inLinkRoles' := if isNewInR then inLinkRoles.modify k (·.push r) else inLinkRoles
        let (inMaxLinks', inLinksByFuncS', outLinksByFuncS') :=
          if hasMaxOne && r < nRoles then
            let iml := if hasMaxOneSubRole[r]! then inMaxLinks.modify k (·.push (h, r, lIdx)) else inMaxLinks
            let (ibf, obf) := (roleSups[r]!).foldl (fun (acc : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))) × Array (Std.HashMap Nat (Array (Nat × Nat × Nat)))) (sup, rfIdx) =>
              let (ibf0, obf0) := acc
              let obf1 :=
                if sup < nRoles && hasMaxOneOnRole[sup]! then
                  obf0.modify h fun m => m.alter sup (fun o => some ((o.getD #[]).push (k, lIdx, rfIdx)))
                else obf0
              let s := invRole sup
              let ibf1 :=
                if s < nRoles && hasMaxOneOnRole[s]! then
                  ibf0.modify k fun m => m.alter s (fun o => some ((o.getD #[]).push (h, lIdx, rfIdx)))
                else ibf0
              (ibf1, obf1)) (inLinksByFuncS, outLinksByFuncS)
            (iml, ibf, obf)
          else (inMaxLinks, inLinksByFuncS, outLinksByFuncS)
        let linkIdx' : LinkIdx := ⟨inLinkRoles', outLinkRoles', inMaxLinks', inLinksByFuncS', outLinksByFuncS'⟩
        let linkSet' := linkSet.insert (h, r, k)
        let linkRolesHK' := linkRolesHK.insert (h, k) (existing.push r)
        let linkQueue' := linkQueue.push lIdx
        (linkFacts', outLinks', inLinks', outLinksByR', inLinksByR', linkSet', linkRolesHK', linkQueue', linkIdx')

  let getOrCreateCtx := fun (elems : Array Nat)
      (contexts : Array (Array Nat)) (ctxMap : Std.HashMap (Array Nat) Nat)
      (subFacts : Array SubFact) (ctxSubIdx : Array (Std.HashMap Nat Nat))
      (ctxSubList : Array (Array (Nat × Nat))) (ctxTopIdx : Array Nat)
      (ctxAlls ctxExLeft : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))))
      (ctxMaxOnes : Array (Std.HashMap Nat (Array (Nat × Nat × Nat))))
      (outLinks inLinks : Array (Array (Nat × Nat × Nat)))
      (outLinksByR inLinksByR : Array (Std.HashMap Nat (Array (Nat × Nat))))
      (linkFacts : Array LinkFact) (linkSet : Std.HashSet (Nat × Nat × Nat))
      (linkRolesHK : Std.HashMap (Nat × Nat) (Array Nat))
      (subQueue exQueue linkQueue : Array Nat) (linkIdx : LinkIdx) =>
    match ctxMap[elems]? with
    | some cid =>
      (some cid, contexts, ctxMap, subFacts, ctxSubIdx, ctxSubList, ctxTopIdx, ctxAlls, ctxExLeft, ctxMaxOnes,
       outLinks, inLinks, outLinksByR, inLinksByR, linkFacts, linkSet, linkRolesHK, subQueue, exQueue, linkQueue, linkIdx)
    | none =>
      if contexts.size >= maxContexts || elems.size > maxCtxSize then
        (none, contexts, ctxMap, subFacts, ctxSubIdx, ctxSubList, ctxTopIdx, ctxAlls, ctxExLeft, ctxMaxOnes,
         outLinks, inLinks, outLinksByR, inLinksByR, linkFacts, linkSet, linkRolesHK, subQueue, exQueue, linkQueue, linkIdx)
      else Id.run do
        let cid := contexts.size
        let mut contexts' := contexts.push elems
        let mut ctxMap' := ctxMap.insert elems cid
        let mut subFacts' := subFacts
        let mut ctxSubIdx' := ctxSubIdx.push {}
        let mut ctxSubList' := ctxSubList.push #[]
        let mut ctxAlls' := ctxAlls.push {}
        let mut ctxExLeft' := ctxExLeft.push {}
        let mut ctxMaxOnes' := ctxMaxOnes.push {}
        let mut outLinks' := outLinks.push #[]
        let mut inLinks' := inLinks.push #[]
        let mut outLinksByR' := outLinksByR.push {}
        let mut inLinksByR' := inLinksByR.push {}
        let mut linkIdx' := linkIdx.pushCtx
        let mut linkFacts' := linkFacts
        let mut linkSet' := linkSet
        let mut linkRolesHK' := linkRolesHK
        let mut subQueue' := subQueue
        let mut exQueue' := exQueue
        let mut linkQueue' := linkQueue
        -- Always insert `top` (`0`) first so we know its exact `sfIdx`
        let topIdx := subFacts'.size
        let ctxTopIdx' := ctxTopIdx.push topIdx
        (subFacts', ctxSubIdx', ctxSubList', subQueue', exQueue') :=
          addSub cid 0 0 .top subFacts' ctxSubIdx' ctxSubList' subQueue' exQueue'
        for pos in [0:elems.size] do
          let c := elems[pos]!
          (subFacts', ctxSubIdx', ctxSubList', subQueue', exQueue') :=
            addSub cid c 0 (.inCtx pos) subFacts' ctxSubIdx' ctxSubList' subQueue' exQueue'
        for (axIdx, rhs) in emptySubs do
          (subFacts', ctxSubIdx', ctxSubList', subQueue', exQueue') :=
            addSub cid rhs 1 (.conj axIdx #[]) subFacts' ctxSubIdx' ctxSubList' subQueue' exQueue'
        for (reflAxIdx, rfIdx, allAxIdx, d) in globalReflD do
          (subFacts', ctxSubIdx', ctxSubList', subQueue', exQueue') :=
            addSub cid d 1 (.reflAll reflAxIdx rfIdx allAxIdx topIdx)
              subFacts' ctxSubIdx' ctxSubList' subQueue' exQueue'
        for (reflAxIdx, r0) in reflRoleAxs do
          let rfIdx := roleFactMap.getD (r0, r0) 0
          (linkFacts', outLinks', inLinks', outLinksByR', inLinksByR', linkSet', linkRolesHK', linkQueue', linkIdx') :=
            addLink cid r0 cid 0 (.reflLink reflAxIdx rfIdx)
              linkFacts' outLinks' inLinks' outLinksByR' inLinksByR' linkSet' linkRolesHK' linkQueue' linkIdx'
        return (some cid, contexts', ctxMap', subFacts', ctxSubIdx', ctxSubList', ctxTopIdx',
                ctxAlls', ctxExLeft', ctxMaxOnes', outLinks', inLinks', outLinksByR', inLinksByR',
                linkFacts', linkSet', linkRolesHK', subQueue', exQueue', linkQueue', linkIdx')

  -- Seed one singleton context for every named class (except `owl:Nothing`)
  for (_, id) in norm.namedClassIds do
    if id != 1 then
      let (_, c1, cm1, sf1, csi1, csl1, cti1, ca1, cel1, cmo1, ol1, il1, obr1, ibr1, lf1, ls1, lrhk1, sq1, eq1, lq1, li1) :=
        getOrCreateCtx #[id] contexts ctxMap subFacts ctxSubIdx ctxSubList ctxTopIdx ctxAlls ctxExLeft ctxMaxOnes
          outLinks inLinks outLinksByR inLinksByR linkFacts linkSet linkRolesHK subQueue exQueue linkQueue linkIdx
      contexts := c1; ctxMap := cm1; subFacts := sf1; ctxSubIdx := csi1
      ctxSubList := csl1; ctxTopIdx := cti1; ctxAlls := ca1; ctxExLeft := cel1; ctxMaxOnes := cmo1
      outLinks := ol1; inLinks := il1; outLinksByR := obr1; inLinksByR := ibr1
      linkFacts := lf1; linkSet := ls1; linkRolesHK := lrhk1
      subQueue := sq1; exQueue := eq1; linkQueue := lq1; linkIdx := li1

  -- Helper: collect all active `maxOne` constraints `(maxAxIdx, sfAIdx, b)` at `(h, s)`
  let getMaxOnesAt := fun (h s : Nat) (ctxTopIdx : Array Nat)
      (ctxMaxOnes : Array (Std.HashMap Nat (Array (Nat × Nat × Nat)))) =>
    let topIdx := ctxTopIdx[h]!
    let g := if s < nRoles then (globalMaxByRole[s]!).map fun (ax, b) => (ax, topIdx, b) else #[]
    let l := (ctxMaxOnes[h]!).getD s #[]
    if g.isEmpty then l else if l.isEmpty then g else g ++ l

  -- 4. Main worklist fixpoint: `subQueue` -> `linkQueue` -> `exQueue` -> `allProp` -> `chainHead`
  while subHead < subQueue.size || linkHead < linkQueue.size || exHead < exQueue.size ||
      !pendingAllLinks.isEmpty || !allPropQueue.isEmpty || !lazyWakeQueue.isEmpty ||
      chainHead < linkFacts.size do
    while subHead < subQueue.size do
      let sfIdx := subQueue[subHead]!
      subHead := subHead + 1
      let sf := subFacts[sfIdx]!
      let h := sf.h
      let c := sf.c
      let rk := sf.rank

      -- (a) Bottom propagation to predecessors
      if c == 1 then
        for (hPrev, _, lIdx) in inLinks[h]! do
          let lRk := linkFacts[lIdx]!.rank
          (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
            addSub hPrev 1 (max rk lRk + 1) (.botLink lIdx sfIdx)
              subFacts ctxSubIdx ctxSubList subQueue exQueue

      -- (b) Unary subsumptions `c ⊑ rhs`
      if c < nCls then
        for (axIdx, rhs) in unarySubs[c]! do
          (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
            addSub h rhs (rk + 1) (.conj axIdx #[sfIdx])
              subFacts ctxSubIdx ctxSubList subQueue exQueue

        -- (c) Binary conjunctions `a1 ∧ a2 ⊑ rhs` (zero allocation on misses, RC=1 on `ctxSubIdx[h]`)
        for (axIdx, other, rhs, cFirst) in binConjWatch[c]! do
          if !(ctxSubIdx[h]!).contains rhs then
            if let some oIdx := (ctxSubIdx[h]!)[other]? then
              let oRk := subFacts[oIdx]!.rank
              let prems := if cFirst then #[sfIdx, oIdx] else #[oIdx, sfIdx]
              (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                addSub h rhs (max rk oRk + 1) (.conj axIdx prems)
                  subFacts ctxSubIdx ctxSubList subQueue exQueue

        -- (c2) Multi-premise (≥3) conjunctions `a1 ∧ ... ∧ an ⊑ rhs`
        for axIdx in multiConjWatch[c]! do
          if let .sub lhs rhs := norm.axioms[axIdx]! then
            if !(ctxSubIdx[h]!).contains rhs && lhs.all (fun a => (ctxSubIdx[h]!).contains a) then
              let mut prems : Array Nat := Array.mkEmpty lhs.size
              let mut maxRk := rk
              for a in lhs do
                if let some pIdx := (ctxSubIdx[h]!)[a]? then
                  prems := prems.push pIdx
                  let prk := subFacts[pIdx]!.rank
                  if prk > maxRk then maxRk := prk
              if prems.size == lhs.size then
                (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                  addSub h rhs (maxRk + 1) (.conj axIdx prems)
                    subFacts ctxSubIdx ctxSubList subQueue exQueue

        -- (e) Non-`Thing` universal right `c ⊑ ∀s.d`
        for (axIdx, s, d) in allRightByA[c]! do
          ctxAlls := ctxAlls.modify h fun m => m.alter s (fun o => some ((o.getD #[]).push (axIdx, sfIdx, d)))
          -- Reflexive self-propagation
          if let some (reflAxIdx, rfIdx) := reflSupWitness[s]? then
            (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
              addSub h d (rk + 1) (.reflAll reflAxIdx rfIdx axIdx sfIdx)
                subFacts ctxSubIdx ctxSubList subQueue exQueue
          -- Defer forward strengthening of existing outgoing links from `h` so all universals
          -- derived on `h` in `subQueue` are batched into ONE `allProp` step (preventing 2^m subsets).
          if s < nRoles && !(outLinks[h]!).isEmpty then
            if !allPropInQ.contains (h, s) then
              allPropInQ := allPropInQ.insert (h, s)
              allPropQueue := allPropQueue.push (h, s)
          -- Backward inverse-universal propagation along incoming links into `h` (distinct-role indexed)
          let sInv := invRole s
          if sInv < nRoles && !(inLinks[h]!).isEmpty then
            let inRoles := linkIdx.inLinkRoles[h]!
            let subsInv := roleSubs[sInv]!
            let hInR := inLinksByR[h]!
            if inRoles.size ≤ subsInv.size then
              for rPrev in inRoles do
                if let some rfIdx := roleFactMap[(rPrev, sInv)]? then
                  for (hPrev, lIdx) in hInR.getD rPrev #[] do
                    let lRk := linkFacts[lIdx]!.rank
                    (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                      addSub hPrev d (max rk lRk + 1) (.invAll axIdx lIdx rfIdx sfIdx)
                        subFacts ctxSubIdx ctxSubList subQueue exQueue
            else
              for (rPrev, rfIdx) in subsInv do
                for (hPrev, lIdx) in hInR.getD rPrev #[] do
                  let lRk := linkFacts[lIdx]!.rank
                  (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                    addSub hPrev d (max rk lRk + 1) (.invAll axIdx lIdx rfIdx sfIdx)
                      subFacts ctxSubIdx ctxSubList subQueue exQueue

        -- (f) Existential left `∃s.c ⊑ b` (register in `ctxExLeft[h][s]` + propagate along incoming links)
        if !(exLeftByA[c]!).isEmpty then
          let hasIn := !(inLinks[h]!).isEmpty
          let inRoles := if hasIn then linkIdx.inLinkRoles[h]! else #[]
          let hInR := if hasIn then inLinksByR[h]! else {}
          for (axIdx, s, b) in exLeftByA[c]! do
            ctxExLeft := ctxExLeft.modify h fun m => m.alter s (fun o => some ((o.getD #[]).push (axIdx, sfIdx, b)))
            if hasIn && s < nRoles then
              let subsS := roleSubs[s]!
              if inRoles.size ≤ subsS.size then
                for rPrev in inRoles do
                  if let some rfIdx := roleFactMap[(rPrev, s)]? then
                    for (hPrev, lIdx) in hInR.getD rPrev #[] do
                      let lRk := linkFacts[lIdx]!.rank
                      (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                        addSub hPrev b (max rk lRk + 1) (.exElim axIdx lIdx rfIdx sfIdx)
                          subFacts ctxSubIdx ctxSubList subQueue exQueue
              else
                for (rPrev, rfIdx) in subsS do
                  for (hPrev, lIdx) in hInR.getD rPrev #[] do
                    let lRk := linkFacts[lIdx]!.rank
                    (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                      addSub hPrev b (max rk lRk + 1) (.exElim axIdx lIdx rfIdx sfIdx)
                        subFacts ctxSubIdx ctxSubList subQueue exQueue

        -- (f1) Schedule batched wakeup of conjunction-gated lazy universals on incoming links of `h`
        if !(lazyCoConjRoles[c]!).isEmpty && !(inLinks[h]!).isEmpty && !lazyWakeInQ.contains h then
          lazyWakeInQ := lazyWakeInQ.insert h
          lazyWakeQueue := lazyWakeQueue.push h

        -- (f2) Horn-SHIQ `maxOne` rules triggered by `(h, c)` (linear canonical-rep siblingMerge + role-indexed parentMerge)
        if hasMaxOne then
          -- Activate non-`Thing` `maxOne c s b` on `h`
          for (maxAxIdx, s, b) in maxOneByA[c]! do
            ctxMaxOnes := ctxMaxOnes.modify h fun m => m.alter s (fun o => some ((o.getD #[]).push (maxAxIdx, sfIdx, b)))
            -- Sibling merges among existing outgoing links of `h` matching `r ⊑* s`
            let mut matchedSib : Array (Nat × Nat × Nat × Nat × Nat) := #[]
            if s < nRoles then
              let hOutR := outLinksByR[h]!
              for (r1, rf1Idx) in roleSubs[s]! do
                for (k1, l1Idx) in hOutR.getD r1 #[] do
                  if let some sfK1B := (ctxSubIdx[k1]!)[b]? then
                    matchedSib := matchedSib.push (r1, rf1Idx, k1, l1Idx, sfK1B)
            for (r1, rf1Idx, k1, l1Idx, sfK1B) in matchedSib do
              if linkFacts.size >= maxLinks then break
              let key := (h, s, b)
              match maxRep[key]? with
              | none =>
                maxRep := maxRep.insert key (r1, rf1Idx, k1, l1Idx, sfK1B)
                maxRoles := maxRoles.insert key #[(r1, rf1Idx, l1Idx, sfK1B)]
              | some (r0, rf0Idx, k0, l0Idx, sfK0B) =>
                let prevRoles := maxRoles.getD key #[]
                if !prevRoles.any (fun e => e.1 == r1) then
                  maxRoles := maxRoles.insert key (prevRoles.push (r1, rf1Idx, l1Idx, sfK1B))
                if k1 != k0 then
                  let k1InK0 := contexts[k1]!.all fun e => (ctxSubIdx[k0]!).contains e
                  let k0InK1 := contexts[k0]!.all fun e => (ctxSubIdx[k1]!).contains e
                  let mRk := max (max rk (max linkFacts[l0Idx]!.rank linkFacts[l1Idx]!.rank))
                                 (max subFacts[sfK0B]!.rank subFacts[sfK1B]!.rank)
                  if k1InK0 && !k0InK1 then
                    if r1 != r0 && !roleFactMap.contains (r0, r1) then
                      (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                        addLink h r1 k0 (mRk + 1)
                          (.siblingMerge maxAxIdx sfIdx l1Idx rf1Idx sfK1B l0Idx rf0Idx sfK0B)
                          linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                  else if k0InK1 then
                    maxRep := maxRep.insert key (r1, rf1Idx, k1, l1Idx, sfK1B)
                    for (rOld, rfOld, lOld, sfOldB) in maxRoles.getD key #[] do
                      if rOld != r1 && !roleFactMap.contains (r1, rOld) && linkFacts.size < maxLinks then
                        let mRkOld := max (max rk (max linkFacts[lOld]!.rank linkFacts[l1Idx]!.rank))
                                          (max subFacts[sfOldB]!.rank subFacts[sfK1B]!.rank)
                        (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                          addLink h rOld k1 (mRkOld + 1)
                            (.siblingMerge maxAxIdx sfIdx lOld rfOld sfOldB l1Idx rf1Idx sfK1B)
                            linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                  else
                    let merged := mergeSortedUnique contexts[k0]! contexts[k1]!
                    let (k?, c1, cm1, sf1, csi1, csl1, cti1, ca1, cel1, cmo1, ol1, il1, obr1, ibr1, lf1, ls1, lrhk1, sq1, eq1, lq1, li1) :=
                      getOrCreateCtx merged contexts ctxMap subFacts ctxSubIdx ctxSubList ctxTopIdx ctxAlls ctxExLeft ctxMaxOnes
                        outLinks inLinks outLinksByR inLinksByR linkFacts linkSet linkRolesHK subQueue exQueue linkQueue linkIdx
                    contexts := c1; ctxMap := cm1; subFacts := sf1; ctxSubIdx := csi1
                    ctxSubList := csl1; ctxTopIdx := cti1; ctxAlls := ca1; ctxExLeft := cel1; ctxMaxOnes := cmo1
                    outLinks := ol1; inLinks := il1; outLinksByR := obr1; inLinksByR := ibr1
                    linkFacts := lf1; linkSet := ls1; linkRolesHK := lrhk1
                    subQueue := sq1; exQueue := eq1; linkQueue := lq1; linkIdx := li1
                    if let some kNew := k? then
                      let prevSz := linkFacts.size
                      (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                        addLink h r0 kNew (mRk + 1)
                          (.siblingMerge maxAxIdx sfIdx l0Idx rf0Idx sfK0B l1Idx rf1Idx sfK1B)
                          linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                      if b == 0 && linkFacts.size > prevSz then
                        let lNewIdx := prevSz
                        let sfNewB := ctxTopIdx[kNew]!
                        let lNewRk := linkFacts[lNewIdx]!.rank
                        maxRep := maxRep.insert key (r0, rf0Idx, kNew, lNewIdx, sfNewB)
                        for (rOld, rfOld, lOld, sfOldB) in maxRoles.getD key #[] do
                          if rOld != r0 && !roleFactMap.contains (r0, rOld) && linkFacts.size < maxLinks then
                            let mRkOld := max (max rk (max linkFacts[lOld]!.rank lNewRk))
                                              (max subFacts[sfOldB]!.rank subFacts[sfNewB]!.rank)
                            (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                              addLink h rOld kNew (mRkOld + 1)
                                (.siblingMerge maxAxIdx sfIdx lOld rfOld sfOldB lNewIdx rf0Idx sfNewB)
                                linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                      else if r1 != r0 && !roleFactMap.contains (r0, r1) && linkFacts.size < maxLinks then
                        (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                          addLink h r1 kNew (mRk + 1)
                            (.siblingMerge maxAxIdx sfIdx l1Idx rf1Idx sfK1B l0Idx rf0Idx sfK0B)
                            linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
            -- Parent merges between `inLinksByFuncS[h][s]` and `outLinksByFuncS[h][s]`
            if s < nRoles then
              let pars := (linkIdx.inLinksByFuncS[h]!).getD s #[]
              let kids := (linkIdx.outLinksByFuncS[h]!).getD s #[]
              if !pars.isEmpty && !kids.isEmpty then
                for (hPrev, l1Idx, rf1Idx) in pars do
                  if let some sfHB := (ctxSubIdx[hPrev]!)[b]? then
                    let baseRk := max (max rk linkFacts[l1Idx]!.rank) subFacts[sfHB]!.rank
                    for (k2, l2Idx, rf2Idx) in kids do
                      if let some sfK2B := (ctxSubIdx[k2]!)[b]? then
                        let baseRk2 := max (max baseRk linkFacts[l2Idx]!.rank) subFacts[sfK2B]!.rank
                        let r2Inv := invRole linkFacts[l2Idx]!.r
                        if r2Inv < nRoles && !roleFactMap.contains (linkFacts[l1Idx]!.r, r2Inv) && linkFacts.size < maxLinks then
                          (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                            addLink hPrev r2Inv h (baseRk2 + 1)
                              (.parentInv maxAxIdx l1Idx rf1Idx sfHB sfIdx l2Idx rf2Idx sfK2B)
                              linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                        for (c2, sfK2C) in ctxSubList[k2]! do
                          if !(ctxSubIdx[hPrev]!).contains c2 then
                            (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                              addSub hPrev c2 (max baseRk2 subFacts[sfK2C]!.rank + 1)
                                (.parentMerge maxAxIdx l1Idx rf1Idx sfHB sfIdx l2Idx rf2Idx sfK2B sfK2C)
                                subFacts ctxSubIdx ctxSubList subQueue exQueue
          -- If `c` is a `maxOne` filler: fire canonical siblingMerge & pre-indexed parentMerge
          if isMaxFiller[c]! then
            for (hPar, r1, l1Idx) in linkIdx.inMaxLinks[h]! do
              for (s, rf1Idx) in roleSups[r1]! do
                if s < nRoles && hasMaxOneOnRole[s]! then
                  for (maxAxIdx, sfAIdx, b) in getMaxOnesAt hPar s ctxTopIdx ctxMaxOnes do
                    if b == c then
                      let key := (hPar, s, b)
                      match maxRep[key]? with
                      | none =>
                        maxRep := maxRep.insert key (r1, rf1Idx, h, l1Idx, sfIdx)
                        maxRoles := maxRoles.insert key #[(r1, rf1Idx, l1Idx, sfIdx)]
                      | some (r0, rf0Idx, k0, l0Idx, sfK0B) =>
                        let prevRoles := maxRoles.getD key #[]
                        if !prevRoles.any (fun e => e.1 == r1) then
                          maxRoles := maxRoles.insert key (prevRoles.push (r1, rf1Idx, l1Idx, sfIdx))
                        if h != k0 && linkFacts.size < maxLinks then
                          let hInK0 := contexts[h]!.all fun e => (ctxSubIdx[k0]!).contains e
                          let k0InH := contexts[k0]!.all fun e => (ctxSubIdx[h]!).contains e
                          let mRk := max (max subFacts[sfAIdx]!.rank (max linkFacts[l0Idx]!.rank linkFacts[l1Idx]!.rank))
                                         (max subFacts[sfK0B]!.rank rk)
                          if hInK0 && !k0InH then
                            if r1 != r0 && !roleFactMap.contains (r0, r1) then
                              (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                                addLink hPar r1 k0 (mRk + 1)
                                  (.siblingMerge maxAxIdx sfAIdx l1Idx rf1Idx sfIdx l0Idx rf0Idx sfK0B)
                                  linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                          else if k0InH then
                            maxRep := maxRep.insert key (r1, rf1Idx, h, l1Idx, sfIdx)
                            for (rOld, rfOld, lOld, sfOldB) in maxRoles.getD key #[] do
                              if rOld != r1 && !roleFactMap.contains (r1, rOld) && linkFacts.size < maxLinks then
                                let mRkOld := max (max subFacts[sfAIdx]!.rank (max linkFacts[lOld]!.rank linkFacts[l1Idx]!.rank))
                                                  (max subFacts[sfOldB]!.rank rk)
                                (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                                  addLink hPar rOld h (mRkOld + 1)
                                    (.siblingMerge maxAxIdx sfAIdx lOld rfOld sfOldB l1Idx rf1Idx sfIdx)
                                    linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                          else
                            let merged := mergeSortedUnique contexts[k0]! contexts[h]!
                            let (k?, c1, cm1, sf1, csi1, csl1, cti1, ca1, cel1, cmo1, ol1, il1, obr1, ibr1, lf1, ls1, lrhk1, sq1, eq1, lq1, li1) :=
                              getOrCreateCtx merged contexts ctxMap subFacts ctxSubIdx ctxSubList ctxTopIdx ctxAlls ctxExLeft ctxMaxOnes
                                outLinks inLinks outLinksByR inLinksByR linkFacts linkSet linkRolesHK subQueue exQueue linkQueue linkIdx
                            contexts := c1; ctxMap := cm1; subFacts := sf1; ctxSubIdx := csi1
                            ctxSubList := csl1; ctxTopIdx := cti1; ctxAlls := ca1; ctxExLeft := cel1; ctxMaxOnes := cmo1
                            outLinks := ol1; inLinks := il1; outLinksByR := obr1; inLinksByR := ibr1
                            linkFacts := lf1; linkSet := ls1; linkRolesHK := lrhk1
                            subQueue := sq1; exQueue := eq1; linkQueue := lq1; linkIdx := li1
                            if let some kNew := k? then
                              let prevSz := linkFacts.size
                              (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                                addLink hPar r0 kNew (mRk + 1)
                                  (.siblingMerge maxAxIdx sfAIdx l0Idx rf0Idx sfK0B l1Idx rf1Idx sfIdx)
                                  linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                              if b == 0 then
                                let repInfo? : Option (Nat × Nat × Nat) :=
                                  if linkFacts.size > prevSz then some (r0, rf0Idx, prevSz)
                                  else
                                    ((outLinks[hPar]!).find? fun (rF, kF, _) =>
                                      kF == kNew && roleFactMap.contains (rF, s)).bind fun (rF, _, lF) =>
                                      (roleFactMap[(rF, s)]?).map fun rfF => (rF, rfF, lF)
                                if let some (rRep, rfRep, lNewIdx) := repInfo? then
                                  let sfNewB := ctxTopIdx[kNew]!
                                  let lNewRk := linkFacts[lNewIdx]!.rank
                                  maxRep := maxRep.insert key (rRep, rfRep, kNew, lNewIdx, sfNewB)
                                  for (rOld, rfOld, lOld, sfOldB) in maxRoles.getD key #[] do
                                    if rOld != rRep && !roleFactMap.contains (rRep, rOld) && linkFacts.size < maxLinks then
                                      let mRkOld := max (max subFacts[sfAIdx]!.rank (max linkFacts[lOld]!.rank lNewRk))
                                                        (max subFacts[sfOldB]!.rank subFacts[sfNewB]!.rank)
                                      (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                                        addLink hPar rOld kNew (mRkOld + 1)
                                          (.siblingMerge maxAxIdx sfAIdx lOld rfOld sfOldB lNewIdx rfRep sfNewB)
                                          linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                              else if r1 != r0 && !roleFactMap.contains (r0, r1) && linkFacts.size < maxLinks then
                                (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                                  addLink hPar r1 kNew (mRk + 1)
                                    (.siblingMerge maxAxIdx sfAIdx l1Idx rf1Idx sfIdx l0Idx rf0Idx sfK0B)
                                    linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                      -- Parent merge with `h` as `k2` through `hPar` (pre-indexed by `s`)
                      for (hGrand, l0Idx, rf0Idx) in (linkIdx.inLinksByFuncS[hPar]!).getD s #[] do
                        if let some sfHB := (ctxSubIdx[hGrand]!)[b]? then
                          let baseRk := max (max subFacts[sfAIdx]!.rank (max linkFacts[l0Idx]!.rank linkFacts[l1Idx]!.rank))
                                            (max subFacts[sfHB]!.rank rk)
                          let r1Inv := invRole r1
                          if r1Inv < nRoles && !roleFactMap.contains (linkFacts[l0Idx]!.r, r1Inv) && linkFacts.size < maxLinks then
                            (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                              addLink hGrand r1Inv hPar (baseRk + 1)
                                (.parentInv maxAxIdx l0Idx rf0Idx sfHB sfAIdx l1Idx rf1Idx sfIdx)
                                linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                          for (c2, sfK2C) in ctxSubList[h]! do
                            if !(ctxSubIdx[hGrand]!).contains c2 then
                              (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                                addSub hGrand c2 (max baseRk subFacts[sfK2C]!.rank + 1)
                                  (.parentMerge maxAxIdx l0Idx rf0Idx sfHB sfAIdx l1Idx rf1Idx sfIdx sfK2C)
                                  subFacts ctxSubIdx ctxSubList subQueue exQueue
            -- Parent merge with `h` as `hPrev` (gaining filler `b = c`, pre-indexed by `s`)
            for (r1, kMid, l1Idx) in outLinks[h]! do
              if r1 < nRoles && !(linkIdx.outLinksByFuncS[kMid]!).isEmpty then
                let midOutFunc := linkIdx.outLinksByFuncS[kMid]!
                for (sInv, rf1Idx) in roleSups[r1]! do
                  let s := invRole sInv
                  if s < nRoles && hasMaxOneOnRole[s]! then
                    let kids := midOutFunc.getD s #[]
                    if !kids.isEmpty then
                      for (maxAxIdx, sfAIdx, b) in getMaxOnesAt kMid s ctxTopIdx ctxMaxOnes do
                        if b == c then
                          let baseRk := max (max rk subFacts[sfAIdx]!.rank) linkFacts[l1Idx]!.rank
                          for (k2, l2Idx, rf2Idx) in kids do
                            if let some sfK2B := (ctxSubIdx[k2]!)[b]? then
                              let baseRk2 := max (max baseRk linkFacts[l2Idx]!.rank) subFacts[sfK2B]!.rank
                              let r2Inv := invRole linkFacts[l2Idx]!.r
                              if r2Inv < nRoles && !roleFactMap.contains (r1, r2Inv) && linkFacts.size < maxLinks then
                                (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                                  addLink h r2Inv kMid (baseRk2 + 1)
                                    (.parentInv maxAxIdx l1Idx rf1Idx sfIdx sfAIdx l2Idx rf2Idx sfK2B)
                                    linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                              for (c2, sfK2C) in ctxSubList[k2]! do
                                if !(ctxSubIdx[h]!).contains c2 then
                                  (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                                    addSub h c2 (max baseRk2 subFacts[sfK2C]!.rank + 1)
                                      (.parentMerge maxAxIdx l1Idx rf1Idx sfIdx sfAIdx l2Idx rf2Idx sfK2B sfK2C)
                                      subFacts ctxSubIdx ctxSubList subQueue exQueue
          -- Propagate newly derived `(h, c)` upward via `parentMerge` (`h` plays `k2`, pre-indexed & zero-alloc)
          if !(linkIdx.inMaxLinks[h]!).isEmpty then
            for (hMid, r2, l2Idx) in linkIdx.inMaxLinks[h]! do
              let midInFunc := linkIdx.inLinksByFuncS[hMid]!
              if !midInFunc.isEmpty then
                let topMid := ctxTopIdx[hMid]!
                let localMaxMid := ctxMaxOnes[hMid]!
                for (s, rf2Idx) in roleSups[r2]! do
                  if s < nRoles && hasMaxOneOnRole[s]! then
                    let pars := midInFunc.getD s #[]
                    if !pars.isEmpty then
                      for (maxAxIdx, b) in globalMaxByRole[s]! do
                        if let some sfK2B := (ctxSubIdx[h]!)[b]? then
                          let baseRk := max (max rk subFacts[topMid]!.rank) (max linkFacts[l2Idx]!.rank subFacts[sfK2B]!.rank)
                          for (hPrev, l1Idx, rf1Idx) in pars do
                            if !(ctxSubIdx[hPrev]!).contains c then
                              if let some sfHB := (ctxSubIdx[hPrev]!)[b]? then
                                let mRk := max baseRk (max linkFacts[l1Idx]!.rank subFacts[sfHB]!.rank)
                                (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                                  addSub hPrev c (mRk + 1)
                                    (.parentMerge maxAxIdx l1Idx rf1Idx sfHB topMid l2Idx rf2Idx sfK2B sfIdx)
                                    subFacts ctxSubIdx ctxSubList subQueue exQueue
                      for (maxAxIdx, sfAIdx, b) in localMaxMid.getD s #[] do
                        if let some sfK2B := (ctxSubIdx[h]!)[b]? then
                          let baseRk := max (max rk subFacts[sfAIdx]!.rank) (max linkFacts[l2Idx]!.rank subFacts[sfK2B]!.rank)
                          for (hPrev, l1Idx, rf1Idx) in pars do
                            if !(ctxSubIdx[hPrev]!).contains c then
                              if let some sfHB := (ctxSubIdx[hPrev]!)[b]? then
                                let mRk := max baseRk (max linkFacts[l1Idx]!.rank subFacts[sfHB]!.rank)
                                (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                                  addSub hPrev c (mRk + 1)
                                    (.parentMerge maxAxIdx l1Idx rf1Idx sfHB sfAIdx l2Idx rf2Idx sfK2B sfIdx)
                                    subFacts ctxSubIdx ctxSubList subQueue exQueue

    -- (d) Existential introduction `c ⊑ ∃r.b` into plain target `#[b]` (after `subQueue` and `linkQueue` drain).
    --     Universal strengthening is deferred until after singleton contexts finish backward `exElim`.
    if subHead >= subQueue.size && linkHead >= linkQueue.size && exHead < exQueue.size then
      let sfIdx := exQueue[exHead]!
      exHead := exHead + 1
      let sf := subFacts[sfIdx]!
      let h := sf.h
      let c := sf.c
      let rk := sf.rank
      if !(ctxSubIdx[h]!).contains 1 then
        for (axIdx, r, b) in exRightByA[c]! do
          if r < nRoles && linkFacts.size < maxLinks then
            let (k?, c1, cm1, sf1, csi1, csl1, cti1, ca1, cel1, cmo1, ol1, il1, obr1, ibr1, lf1, ls1, lrhk1, sq1, eq1, lq1, li1) :=
              getOrCreateCtx #[b] contexts ctxMap subFacts ctxSubIdx ctxSubList ctxTopIdx ctxAlls ctxExLeft ctxMaxOnes
                outLinks inLinks outLinksByR inLinksByR linkFacts linkSet linkRolesHK subQueue exQueue linkQueue linkIdx
            contexts := c1; ctxMap := cm1; subFacts := sf1; ctxSubIdx := csi1
            ctxSubList := csl1; ctxTopIdx := cti1; ctxAlls := ca1; ctxExLeft := cel1; ctxMaxOnes := cmo1
            outLinks := ol1; inLinks := il1; outLinksByR := obr1; inLinksByR := ibr1
            linkFacts := lf1; linkSet := ls1; linkRolesHK := lrhk1
            subQueue := sq1; exQueue := eq1; linkQueue := lq1; linkIdx := li1
            if let some kId := k? then
              (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                addLink h r kId (rk + 1) (.exIntro axIdx sfIdx #[])
                  linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx

    -- Process newly derived links (non-chain rules first; defer `allProp` to `pendingAllLinks`)
    while linkHead < linkQueue.size do
      let lIdx := linkQueue[linkHead]!
      linkHead := linkHead + 1
      let lf := linkFacts[lIdx]!
      let h := lf.h
      let r := lf.r
      let k := lf.k
      let lRk := lf.rank

      -- (g) Bottom propagation if `k` already entails `⊥`
      if let some botIdx := (ctxSubIdx[k]!)[1]? then
        let bRk := subFacts[botIdx]!.rank
        (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
          addSub h 1 (max lRk bRk + 1) (.botLink lIdx botIdx)
            subFacts ctxSubIdx ctxSubList subQueue exQueue

      -- (h) Defer universal strengthening until after `subQueue`, `linkQueue`, and `exQueue` drain
      if !supersededLink.getD lIdx false && r < nRoles then
        pendingAllLinks := pendingAllLinks.push lIdx

      -- (i) Role-indexed existential elimination & inverse-universal firing in O(|roleSups[r]|)
      if r < nRoles then
        let topIdxK := ctxTopIdx[k]!
        let kAlls := ctxAlls[k]!
        let kExL := ctxExLeft[k]!
        for (s, rfIdx) in roleSups[r]! do
          let sInv := invRole s
          if sInv < nRoles then
            for (allAxIdx, d) in globalAllByRole[sInv]! do
              (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                addSub h d (lRk + 1) (.invAll allAxIdx lIdx rfIdx topIdxK)
                  subFacts ctxSubIdx ctxSubList subQueue exQueue
            for (allAxIdx, sfKIdx, d) in kAlls.getD sInv #[] do
              let aRk := subFacts[sfKIdx]!.rank
              (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                addSub h d (max lRk aRk + 1) (.invAll allAxIdx lIdx rfIdx sfKIdx)
                  subFacts ctxSubIdx ctxSubList subQueue exQueue
          for (axIdx, sfKIdx, b) in kExL.getD s #[] do
            let aRk := subFacts[sfKIdx]!.rank
            (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
              addSub h b (max lRk aRk + 1) (.exElim axIdx lIdx rfIdx sfKIdx)
                subFacts ctxSubIdx ctxSubList subQueue exQueue

      -- (k) Horn-SHIQ `maxOne` canonical siblingMerge & pre-indexed parentMerge triggered by new link `(h, r, k)`
      if hasMaxOne && r < nRoles then
        if hasMaxOneSubRole[r]! then
          for (s, rf1Idx) in roleSups[r]! do
            if s < nRoles && hasMaxOneOnRole[s]! then
              for (maxAxIdx, sfAIdx, b) in getMaxOnesAt h s ctxTopIdx ctxMaxOnes do
                if let some sfKB := (ctxSubIdx[k]!)[b]? then
                  let key := (h, s, b)
                  match maxRep[key]? with
                  | none =>
                    maxRep := maxRep.insert key (r, rf1Idx, k, lIdx, sfKB)
                    maxRoles := maxRoles.insert key #[(r, rf1Idx, lIdx, sfKB)]
                  | some (r0, rf0Idx, k0, l0Idx, sfK0B) =>
                    let prevRoles := maxRoles.getD key #[]
                    if !prevRoles.any (fun e => e.1 == r) then
                      maxRoles := maxRoles.insert key (prevRoles.push (r, rf1Idx, lIdx, sfKB))
                    if k != k0 && linkFacts.size < maxLinks then
                      let kInK0 := contexts[k]!.all fun e => (ctxSubIdx[k0]!).contains e
                      let k0InK := contexts[k0]!.all fun e => (ctxSubIdx[k]!).contains e
                      let mRk := max (max subFacts[sfAIdx]!.rank (max linkFacts[l0Idx]!.rank lRk))
                                     (max subFacts[sfK0B]!.rank subFacts[sfKB]!.rank)
                      if kInK0 && !k0InK then
                        if r != r0 && !roleFactMap.contains (r0, r) then
                          (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                            addLink h r k0 (mRk + 1)
                              (.siblingMerge maxAxIdx sfAIdx lIdx rf1Idx sfKB l0Idx rf0Idx sfK0B)
                              linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                      else if k0InK then
                        maxRep := maxRep.insert key (r, rf1Idx, k, lIdx, sfKB)
                        for (rOld, rfOld, lOld, sfOldB) in maxRoles.getD key #[] do
                          if rOld != r && !roleFactMap.contains (r, rOld) && linkFacts.size < maxLinks then
                            let mRkOld := max (max subFacts[sfAIdx]!.rank (max linkFacts[lOld]!.rank lRk))
                                              (max subFacts[sfOldB]!.rank subFacts[sfKB]!.rank)
                            (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                              addLink h rOld k (mRkOld + 1)
                                (.siblingMerge maxAxIdx sfAIdx lOld rfOld sfOldB lIdx rf1Idx sfKB)
                                linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                      else
                        let merged := mergeSortedUnique contexts[k0]! contexts[k]!
                        let (k?, c1, cm1, sf1, csi1, csl1, cti1, ca1, cel1, cmo1, ol1, il1, obr1, ibr1, lf1, ls1, lrhk1, sq1, eq1, lq1, li1) :=
                          getOrCreateCtx merged contexts ctxMap subFacts ctxSubIdx ctxSubList ctxTopIdx ctxAlls ctxExLeft ctxMaxOnes
                            outLinks inLinks outLinksByR inLinksByR linkFacts linkSet linkRolesHK subQueue exQueue linkQueue linkIdx
                        contexts := c1; ctxMap := cm1; subFacts := sf1; ctxSubIdx := csi1
                        ctxSubList := csl1; ctxTopIdx := cti1; ctxAlls := ca1; ctxExLeft := cel1; ctxMaxOnes := cmo1
                        outLinks := ol1; inLinks := il1; outLinksByR := obr1; inLinksByR := ibr1
                        linkFacts := lf1; linkSet := ls1; linkRolesHK := lrhk1
                        subQueue := sq1; exQueue := eq1; linkQueue := lq1; linkIdx := li1
                        if let some kNew := k? then
                          let prevSz := linkFacts.size
                          (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                            addLink h r0 kNew (mRk + 1)
                              (.siblingMerge maxAxIdx sfAIdx l0Idx rf0Idx sfK0B lIdx rf1Idx sfKB)
                              linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                          if b == 0 then
                            let repInfo? : Option (Nat × Nat × Nat) :=
                              if linkFacts.size > prevSz then some (r0, rf0Idx, prevSz)
                              else
                                ((outLinks[h]!).find? fun (rF, kF, _) =>
                                  kF == kNew && roleFactMap.contains (rF, s)).bind fun (rF, _, lF) =>
                                  (roleFactMap[(rF, s)]?).map fun rfF => (rF, rfF, lF)
                            if let some (rRep, rfRep, lNewIdx) := repInfo? then
                              let sfNewB := ctxTopIdx[kNew]!
                              let lNewRk := linkFacts[lNewIdx]!.rank
                              maxRep := maxRep.insert key (rRep, rfRep, kNew, lNewIdx, sfNewB)
                              for (rOld, rfOld, lOld, sfOldB) in maxRoles.getD key #[] do
                                if rOld != rRep && !roleFactMap.contains (rRep, rOld) && linkFacts.size < maxLinks then
                                  let mRkOld := max (max subFacts[sfAIdx]!.rank (max linkFacts[lOld]!.rank lNewRk))
                                                    (max subFacts[sfOldB]!.rank subFacts[sfNewB]!.rank)
                                  (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                                    addLink h rOld kNew (mRkOld + 1)
                                      (.siblingMerge maxAxIdx sfAIdx lOld rfOld sfOldB lNewIdx rfRep sfNewB)
                                      linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                          else if r != r0 && !roleFactMap.contains (r0, r) && linkFacts.size < maxLinks then
                            (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                              addLink h r kNew (mRk + 1)
                                (.siblingMerge maxAxIdx sfAIdx lIdx rf1Idx sfKB l0Idx rf0Idx sfK0B)
                                linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                  -- Parent merge with `(h, r, k)` as `l2` (pre-indexed by `s`)
                  for (hPrev, l1Idx, rf0Idx) in (linkIdx.inLinksByFuncS[h]!).getD s #[] do
                    if let some sfHB := (ctxSubIdx[hPrev]!)[b]? then
                      let baseRk := max (max subFacts[sfAIdx]!.rank (max linkFacts[l1Idx]!.rank lRk))
                                        (max subFacts[sfHB]!.rank subFacts[sfKB]!.rank)
                      let rInv := invRole r
                      if rInv < nRoles && !roleFactMap.contains (linkFacts[l1Idx]!.r, rInv) && linkFacts.size < maxLinks then
                        (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                          addLink hPrev rInv h (baseRk + 1)
                            (.parentInv maxAxIdx l1Idx rf0Idx sfHB sfAIdx lIdx rf1Idx sfKB)
                            linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                      for (c2, sfK2C) in ctxSubList[k]! do
                        if !(ctxSubIdx[hPrev]!).contains c2 then
                          (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                            addSub hPrev c2 (max baseRk subFacts[sfK2C]!.rank + 1)
                              (.parentMerge maxAxIdx l1Idx rf0Idx sfHB sfAIdx lIdx rf1Idx sfKB sfK2C)
                              subFacts ctxSubIdx ctxSubList subQueue exQueue
        -- Parent merge with `(h, r, k)` as `l1` (pre-indexed by `s`)
        if !(linkIdx.outLinksByFuncS[k]!).isEmpty then
          let kOutFunc := linkIdx.outLinksByFuncS[k]!
          for (sInv, rf1Idx) in roleSups[r]! do
            let s := invRole sInv
            if s < nRoles && hasMaxOneOnRole[s]! then
              let kids := kOutFunc.getD s #[]
              if !kids.isEmpty then
                for (maxAxIdx, sfAIdx, b) in getMaxOnesAt k s ctxTopIdx ctxMaxOnes do
                  if let some sfHB := (ctxSubIdx[h]!)[b]? then
                    let baseRk := max (max subFacts[sfAIdx]!.rank lRk) subFacts[sfHB]!.rank
                    for (k2, l2Idx, rf2Idx) in kids do
                      if let some sfK2B := (ctxSubIdx[k2]!)[b]? then
                        let baseRk2 := max (max baseRk linkFacts[l2Idx]!.rank) subFacts[sfK2B]!.rank
                        let r2Inv := invRole linkFacts[l2Idx]!.r
                        if r2Inv < nRoles && !roleFactMap.contains (r, r2Inv) && linkFacts.size < maxLinks then
                          (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                            addLink h r2Inv k (baseRk2 + 1)
                              (.parentInv maxAxIdx lIdx rf1Idx sfHB sfAIdx l2Idx rf2Idx sfK2B)
                              linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
                        for (c2, sfK2C) in ctxSubList[k2]! do
                          if !(ctxSubIdx[h]!).contains c2 then
                            (subFacts, ctxSubIdx, ctxSubList, subQueue, exQueue) :=
                              addSub h c2 (max baseRk2 subFacts[sfK2C]!.rank + 1)
                                (.parentMerge maxAxIdx lIdx rf1Idx sfHB sfAIdx l2Idx rf2Idx sfK2B sfK2C)
                                subFacts ctxSubIdx ctxSubList subQueue exQueue

    -- (i2) Deferred batched forward universal strengthening (`pendingAllLinks` + `allPropQueue` +
    --      `lazyWakeQueue`) ONLY after `subQueue`, `linkQueue`, and `exQueue` are all empty.
    if subHead >= subQueue.size && linkHead >= linkQueue.size && exHead >= exQueue.size &&
        (!pendingAllLinks.isEmpty || !allPropQueue.isEmpty || !lazyWakeQueue.isEmpty) then
      let mut candLinks : Array Nat := #[]
      let mut candSeen : Std.HashSet Nat := {}
      let pushCand := fun (lIdx : Nat) (candLinks : Array Nat) (candSeen : Std.HashSet Nat) =>
        if supersededLink.getD lIdx false || candSeen.contains lIdx then (candLinks, candSeen)
        else (candLinks.push lIdx, candSeen.insert lIdx)
      if !pendingAllLinks.isEmpty then
        let batch := pendingAllLinks
        pendingAllLinks := #[]
        for lIdx in batch do
          (candLinks, candSeen) := pushCand lIdx candLinks candSeen
      if !allPropQueue.isEmpty then
        let batch := allPropQueue
        allPropQueue := #[]
        allPropInQ := {}
        for (h, s) in batch do
          if !(ctxSubIdx[h]!).contains 1 then
            let outRoles := linkIdx.outLinkRoles[h]!
            let subsS := roleSubs[s]!
            let hOutR := outLinksByR[h]!
            if outRoles.size ≤ subsS.size then
              for r in outRoles do
                if roleFactMap.contains (r, s) then
                  for (_, lIdx) in hOutR.getD r #[] do
                    (candLinks, candSeen) := pushCand lIdx candLinks candSeen
            else
              for (r, _) in subsS do
                for (_, lIdx) in hOutR.getD r #[] do
                  (candLinks, candSeen) := pushCand lIdx candLinks candSeen
      if !lazyWakeQueue.isEmpty then
        let batch := lazyWakeQueue
        lazyWakeQueue := #[]
        lazyWakeInQ := {}
        for k in batch do
          if !(ctxSubIdx[k]!).contains 1 then
            for (_, _, lIdx) in inLinks[k]! do
              (candLinks, candSeen) := pushCand lIdx candLinks candSeen
      for lIdx in candLinks do
        if linkFacts.size >= maxLinks then break
        if supersededLink.getD lIdx false then continue
        let lf := linkFacts[lIdx]!
        let h := lf.h; let r := lf.r; let k := lf.k; let lRk := lf.rank
        if r < nRoles && !(ctxSubIdx[h]!).contains 1 && !(ctxSubIdx[k]!).contains 1 then
          let kKnown := ctxSubIdx[k]!
          let elems0 := contexts[k]!
          let topIdxH := ctxTopIdx[h]!
          let localAlls := ctxAlls[h]!
          let mut extraDs : Array Nat := #[]
          let mut allPrems : Array (Nat × Nat × Nat) := #[]
          let mut maxAllRk := lRk
          for (s, rfIdx) in roleSups[r]! do
            for (allAxIdx, d) in globalAllByRole[s]! do
              if !kKnown.contains d && isLazyUsefulAt kKnown d && !extraDs.contains d then
                extraDs := insertSortedUnique extraDs d
                allPrems := allPrems.push (allAxIdx, topIdxH, rfIdx)
            for (allAxIdx, sfAllIdx, d) in localAlls.getD s #[] do
              if !kKnown.contains d && isLazyUsefulAt kKnown d && !extraDs.contains d then
                extraDs := insertSortedUnique extraDs d
                allPrems := allPrems.push (allAxIdx, sfAllIdx, rfIdx)
                let aRk := subFacts[sfAllIdx]!.rank
                if aRk > maxAllRk then maxAllRk := aRk
          if !extraDs.isEmpty then
            let newElems := mergeSortedUnique elems0 extraDs
            let (k?, c1, cm1, sf1, csi1, csl1, cti1, ca1, cel1, cmo1, ol1, il1, obr1, ibr1, lf1, ls1, lrhk1, sq1, eq1, lq1, li1) :=
              getOrCreateCtx newElems contexts ctxMap subFacts ctxSubIdx ctxSubList ctxTopIdx ctxAlls ctxExLeft ctxMaxOnes
                outLinks inLinks outLinksByR inLinksByR linkFacts linkSet linkRolesHK subQueue exQueue linkQueue linkIdx
            contexts := c1; ctxMap := cm1; subFacts := sf1; ctxSubIdx := csi1
            ctxSubList := csl1; ctxTopIdx := cti1; ctxAlls := ca1; ctxExLeft := cel1; ctxMaxOnes := cmo1
            outLinks := ol1; inLinks := il1; outLinksByR := obr1; inLinksByR := ibr1
            linkFacts := lf1; linkSet := ls1; linkRolesHK := lrhk1
            subQueue := sq1; exQueue := eq1; linkQueue := lq1; linkIdx := li1
            if let some kNew := k? then
              (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                addLink h r kNew (maxAllRk + 1) (.allProp lIdx allPrems)
                  linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
              if kNew != k then
                while supersededLink.size < linkFacts.size do supersededLink := supersededLink.push false
                if lIdx < supersededLink.size then supersededLink := supersededLink.set! lIdx true

    -- (j) Deferred role-indexed chain composition (`h -r1-> k1 -r2-> k2` ⇒ `h -s-> k2`),
    --     only for roles `s` that can actually feed downstream rules (`usefulRole[s]`),
    --     and only after `subQueue`, `pendingAllLinks`, `allPropQueue`, `lazyWakeQueue`, `linkQueue`, and `exQueue` are drained.
    if subHead >= subQueue.size && pendingAllLinks.isEmpty && allPropQueue.isEmpty && lazyWakeQueue.isEmpty &&
        linkHead >= linkQueue.size && exHead >= exQueue.size &&
        chainHead < linkFacts.size then
      let lIdx := chainHead
      chainHead := chainHead + 1
      if !supersededLink.getD lIdx false then
        let lf := linkFacts[lIdx]!
        let h := lf.h
        let r := lf.r
        let k := lf.k
        let lRk := lf.rank
        if r < nRoles && h != k && linkFacts.size < maxLinks then
          for (s1, rf1Idx) in roleSups[r]! do
            for (axIdx, s2, s) in chainsByS1[s1]! do
              if s < nRoles && usefulRole[s]! && s2 < nRoles then
                let kOut := outLinksByR[k]!
                for (r2, rf2Idx) in roleSubs[s2]! do
                  for (k2, l2Idx) in kOut.getD r2 #[] do
                    if k != k2 && !supersededLink.getD l2Idx false && linkFacts.size < maxLinks then
                      let r2Rk := linkFacts[l2Idx]!.rank
                      (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                        addLink h s k2 (max lRk r2Rk + 1) (.chainComp axIdx lIdx rf1Idx l2Idx rf2Idx)
                          linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx
          for (s2, rf2Idx) in roleSups[r]! do
            for (axIdx, s1, s) in chainsByS2[s2]! do
              if s < nRoles && usefulRole[s]! && s1 < nRoles then
                let hIn := inLinksByR[h]!
                for (r1, rf1Idx) in roleSubs[s1]! do
                  for (hPrev, l1Idx) in hIn.getD r1 #[] do
                    if hPrev != h && !supersededLink.getD l1Idx false && linkFacts.size < maxLinks then
                      let r1Rk := linkFacts[l1Idx]!.rank
                      (linkFacts, outLinks, inLinks, outLinksByR, inLinksByR, linkSet, linkRolesHK, linkQueue, linkIdx) :=
                        addLink hPrev s k (max lRk r1Rk + 1) (.chainComp axIdx l1Idx rf1Idx lIdx rf2Idx)
                          linkFacts outLinks inLinks outLinksByR inLinksByR linkSet linkRolesHK linkQueue linkIdx

  return {
    contexts := contexts
    roleFacts := roleFacts
    subFacts := subFacts
    linkFacts := linkFacts
  }

/-! ### 5. Certified Named-Class Extraction & Public Entry Point -/

/-- Certified lower-bound output of Horn-$\mathcal{SHI}$ saturation. -/
structure HornCBResult where
  subs : List (IRI × IRI)
  unsats : List IRI
  isPureHornSHIQ : Bool
  verified : Bool
  deriving Repr, Inhabited

/-- Extract all named-class subsumptions `(a, b)` from singleton contexts in `cert.subFacts`. -/
def extractNamedSubs (norm : NormResult) (cert : CBCert) : List (IRI × IRI) :=
  cert.subFacts.toList.filterMap fun sf =>
    match cert.contexts[sf.h]? with
    | some ctx =>
      if ctx.size == 1 then
        match (ctx[0]? : Option Nat) with
        | some idA =>
          match norm.table.classes[idA]?, norm.table.classes[sf.c]? with
          | some (ClassExpr.named a), some (ClassExpr.named b) => some (a, b)
          | _, _ => none
        | none => none
      else none
    | none => none

/-- Extract all named classes `a` whose singleton context entails `owl:Nothing` (`c = 1`). -/
def extractNamedUnsats (norm : NormResult) (cert : CBCert) : List IRI :=
  cert.subFacts.toList.filterMap fun sf =>
    if sf.c == 1 then
      match cert.contexts[sf.h]? with
      | some ctx =>
        if ctx.size == 1 then
          match (ctx[0]? : Option Nat) with
          | some idA =>
            match norm.table.classes[idA]? with
            | some (ClassExpr.named a) => some a
            | _ => none
          | none => none
        else none
      | none => none
    else none

/-- Run Horn-$\mathcal{SHIQ}$ extraction, Horn-$\mathcal{SHI}$ saturation, and parallel
    kernel-verified soundness checking on `o`. Only returns facts if `checkCBSound` passes.
    Automatically scales context and link budgets so all named-class singleton contexts
    are always covered even on 10k–50k class non-Horn ontologies. -/
def runHornCB (o : Ontology) (numWorkers : Nat := 8)
    (maxContexts : Nat := 4096) (maxCtxSize : Nat := 10) (maxLinks : Nat := 32768) : HornCBResult :=
  let norm := extractHornSHIQ o
  let effMaxContexts := max maxContexts (norm.namedClassIds.size + 4096)
  let effMaxLinks := max maxLinks (norm.namedClassIds.size * 8)
  let cert := saturateHornSHI norm effMaxContexts maxCtxSize effMaxLinks
  if checkCBSound norm cert numWorkers then
    { subs := extractNamedSubs norm cert
      unsats := extractNamedUnsats norm cert
      isPureHornSHIQ := norm.isPureHornSHIQ
      verified := true }
  else
    { subs := [], unsats := [], isPureHornSHIQ := false, verified := false }

private theorem ctxHolds_singleton_of_getElem? {dm : DatatypeMap} {t : CBTable}
    {i : Interpretation dm} {ctx : Array Nat} {idA : Nat} {a : IRI} {x : i.Object}
    (hsz : ctx.size = 1) (h0 : ctx[0]? = some idA)
    (heq : t.classes[idA]? = some (.named a)) (hx : i.classes a x) :
    ctxHolds t i x ctx := by
  intro c hc
  obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem hc
  have hj0 : j = 0 := by
    have : j < ctx.size := by simpa using hjlt
    omega
  subst hj0
  have hlt0 : 0 < ctx.size := by omega
  have hget : ctx[0]? = some ctx[0] := Array.getElem?_eq_getElem hlt0
  rw [h0] at hget
  have hid : ctx[0] = idA := (Option.some.inj hget).symm
  change classHolds i x (t.exprOf ctx[0])
  rw [hid]
  simp only [CBTable.exprOf, heq, Option.getD_some, classHolds]
  exact hx

/-- Every named subsumption read off a checked certificate is entailed, for every datatype map. -/
theorem extractNamedSubs_sound {dm : DatatypeMap} {o : Ontology} {cert : CBCert} {numWorkers : Nat}
    (hcheck : checkCBSound (extractHornSHIQ o) cert numWorkers = true) {a b : IRI}
    (hmem : (a, b) ∈ extractNamedSubs (extractHornSHIQ o) cert) :
    Entails dm o [.subClassOf (.named a) (.named b)] := by
  simp only [extractNamedSubs, List.mem_filterMap] at hmem
  obtain ⟨sf, hsfMem, hsfEq⟩ := hmem
  intro i ⟨assign, hsat⟩
  let j := i.withAnonymous assign
  have ⟨hwf, hax, _⟩ := extractHornSHIQ_sound (i := j) hsat
  have ⟨_, hSubHolds, _⟩ := checkCBSound_holds hwf hax hcheck
  obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem hsfMem
  have hidxLt' : idx < cert.subFacts.size := by simpa using hidxLt
  have hsfGet : cert.subFacts[idx]? = some sf := by
    rw [Array.getElem?_eq_getElem hidxLt']; exact congrArg some hidxEq
  have hsfH := hSubHolds idx sf hsfGet
  cases hctx : cert.contexts[sf.h]? with
  | none => simp [hctx] at hsfEq
  | some ctx =>
    simp only [hctx] at hsfEq
    split at hsfEq
    · rename_i hsz
      have hsz' : ctx.size = 1 := beq_iff_eq.mp hsz
      cases h0 : (ctx[0]? : Option Nat) with
      | none => simp [h0] at hsfEq
      | some idA =>
        simp only [h0] at hsfEq
        cases hca : (extractHornSHIQ o).table.classes[idA]? with
        | none => simp [hca] at hsfEq
        | some ea =>
          cases hcb : (extractHornSHIQ o).table.classes[sf.c]? with
          | none => simp [hca, hcb] at hsfEq
          | some eb =>
            simp only [hca, hcb] at hsfEq
            cases ea with
            | named a' =>
              cases eb with
              | named b' =>
                cases hsfEq
                refine ⟨assign, fun q hq => ?_⟩
                simp only [List.mem_singleton] at hq; subst hq
                intro x hx
                have hctxX := ctxHolds_singleton_of_getElem? hsz' h0 hca hx
                have hres := hsfH ctx hctx x hctxX
                simpa [CBTable.exprOf, hcb, classHolds] using hres
              | _ => cases hsfEq
            | _ => cases hsfEq
    · cases hsfEq

/-- Every named class read off a checked certificate as unsatisfiable is, for every datatype map. -/
theorem extractNamedUnsats_sound {dm : DatatypeMap} {o : Ontology} {cert : CBCert} {numWorkers : Nat}
    (hcheck : checkCBSound (extractHornSHIQ o) cert numWorkers = true) {a : IRI}
    (hmem : a ∈ extractNamedUnsats (extractHornSHIQ o) cert) :
    Entails dm o [.subClassOf (.named a) (.named nothing)] := by
  simp only [extractNamedUnsats, List.mem_filterMap] at hmem
  obtain ⟨sf, hsfMem, hsfEq⟩ := hmem
  intro i ⟨assign, hsat⟩
  let j := i.withAnonymous assign
  have ⟨hwf, hax, _⟩ := extractHornSHIQ_sound (i := j) hsat
  have ⟨_, hSubHolds, _⟩ := checkCBSound_holds hwf hax hcheck
  obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem hsfMem
  have hidxLt' : idx < cert.subFacts.size := by simpa using hidxLt
  have hsfGet : cert.subFacts[idx]? = some sf := by
    rw [Array.getElem?_eq_getElem hidxLt']; exact congrArg some hidxEq
  have hsfH := hSubHolds idx sf hsfGet
  split at hsfEq
  · rename_i hc1
    have hc1' : sf.c = 1 := beq_iff_eq.mp hc1
    cases hctx : cert.contexts[sf.h]? with
    | none => simp [hctx] at hsfEq
    | some ctx =>
      simp only [hctx] at hsfEq
      split at hsfEq
      · rename_i hsz
        have hsz' : ctx.size = 1 := beq_iff_eq.mp hsz
        cases h0 : (ctx[0]? : Option Nat) with
        | none => simp [h0] at hsfEq
        | some idA =>
          simp only [h0] at hsfEq
          cases hca : (extractHornSHIQ o).table.classes[idA]? with
          | none => simp [hca] at hsfEq
          | some ea =>
            simp only [hca] at hsfEq
            cases ea with
            | named a' =>
              cases hsfEq
              refine ⟨assign, fun q hq => ?_⟩
              simp only [List.mem_singleton] at hq; subst hq
              intro x hx
              have hctxX := ctxHolds_singleton_of_getElem? hsz' h0 hca hx
              have hres := hsfH ctx hctx x hctxX
              rw [hc1', CBTable.exprOf_one hwf] at hres
              exact hres
            | _ => cases hsfEq
      · cases hsfEq
  · cases hsfEq

/-- Kernel soundness theorem for `runHornCB`: every returned `(a, b)` in `subs` is
    semantically entailed by `o` under arbitrary `DatatypeMap`. -/
theorem runHornCB_subs_sound {dm : DatatypeMap} {o : Ontology}
    {numWorkers maxContexts maxCtxSize maxLinks : Nat} {a b : IRI}
    (hmem : (a, b) ∈ (runHornCB o numWorkers maxContexts maxCtxSize maxLinks).subs) :
    Entails dm o [.subClassOf (.named a) (.named b)] := by
  dsimp only [runHornCB] at hmem
  split at hmem
  · rename_i hcheck
    exact extractNamedSubs_sound hcheck hmem
  · simp at hmem

/-- Kernel soundness theorem for `runHornCB`: every returned `a` in `unsats` is
    semantically unsatisfiable in `o` under arbitrary `DatatypeMap`. -/
theorem runHornCB_unsats_sound {dm : DatatypeMap} {o : Ontology}
    {numWorkers maxContexts maxCtxSize maxLinks : Nat} {a : IRI}
    (hmem : a ∈ (runHornCB o numWorkers maxContexts maxCtxSize maxLinks).unsats) :
    Entails dm o [.subClassOf (.named a) (.named nothing)] := by
  dsimp only [runHornCB] at hmem
  split at hmem
  · rename_i hcheck
    exact extractNamedUnsats_sound hcheck hmem
  · simp at hmem

/-- Worker-count invariance of `runHornCB`: `checkCBSound` is independent of `numWorkers`. -/
theorem checkCBSound_workers_eq (norm : NormResult) (cert : CBCert) (w : Nat) :
    checkCBSound norm cert w = checkCBSound norm cert 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkCBSound, Bool.and_eq_true, allRangePar_iff]

theorem runHornCB_workers_eq (o : Ontology) (w maxContexts maxCtxSize maxLinks : Nat) :
    runHornCB o w maxContexts maxCtxSize maxLinks =
      runHornCB o 1 maxContexts maxCtxSize maxLinks := by
  dsimp only [runHornCB]
  rw [checkCBSound_workers_eq]

end Sabrina.OWL2.HornCB
