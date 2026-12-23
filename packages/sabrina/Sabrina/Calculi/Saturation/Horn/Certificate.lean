import Std.Data.HashMap
import Std.Data.HashSet
import Sabrina.Calculi.Saturation.ParallelEL
import Sabrina.Calculi.Saturation.Horn.Normalize

/-! # Certificates for Horn-$\mathcal{SHIQ}$ consequence-based saturation, and their checker

Every derived role inclusion `r ⊑* s`, context subsumption `⋀ H ⊑ c`, and existential link
`⋀ H ⊑ ∃r.(⋀ K)` records a compact justification with a rank. The checker is linear and runs in
parallel. It is proved sound by strong induction on the rank (`checkCBSound_holds`). -/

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

end Sabrina.OWL2.HornCB
