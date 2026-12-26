import Sabrina.Kernel.SaturationCompleteness

/-! # Certified refutation proofs over Interned CoreTBox IDs

    Defines `IntRefute`, a compact proof tree over `CoreTBox p` integer concept/role IDs
    with O(1)-per-step checking (`checkIntRefute` / `checkIntRefuteRoot`) and kernel-verified
    soundness (`checkIntRefute_sound`) under `datatypeMap` using strictly standard axioms.

    Supported rules:
    - Saturation bridge: `clashSat`, `satTransfer` (verified via saturation soundness, `runWithABox_satFactsSound`)
    - Clashes: `clashBot`, `clashDual`, `clashNeqSelf`, `clashIrref`, `clashAsym`, `clashDisj`,
      `clashSelfNeg`, `clashDiffInd`, `clashNegObj`, `clashData` (via `solveDataCSP_none_unsat`)
    - Linear rules: `addTop`, `told`, `conjElim`, `conjIntro`, `disjIntro`, `existIntro`,
      `selfIntro`, `selfElim`, `reflexiveEdge`, `roleSub`, `roleInv`, `roleChain`,
      `existsElim` (`some` and `min`), `allElim`, `nomMerge`, `introNom`,
      `aboxClass`, `aboxObj`, `aboxSame`, `aboxData`, `dataImpliesStep`
    - Branching rules: `disjElim`, `choose` (LEM), `maxMerge` (qualified `≤ m` pigeonhole)
-/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification
open Sabrina.OWL2.SatGraph.SatCheck

/-! ### 2. Refutation Branch State & Operations -/

/-- Branch state maintained while checking an `IntRefute` proof tree. -/
structure RBranch where
  labels : Std.HashMap Nat (Std.HashSet Nat) := {}
  edges : Std.HashSet (Nat × Nat × Nat) := {}
  negs : Std.HashSet (Nat × Nat) := {}
  nextNode : Nat := 1

namespace RBranch

def hasLabel (b : RBranch) (u k : Nat) : Bool :=
  (b.labels.getD u {}).contains k

def addLabel (b : RBranch) (u k : Nat) : RBranch :=
  if u < b.nextNode then
    { b with labels := b.labels.alter u fun o => some ((o.getD {}).insert k) }
  else b

def addLabels (b : RBranch) (u : Nat) (ks : Array Nat) : RBranch :=
  if u < b.nextNode then
    let s := ks.foldl (init := b.labels.getD u {}) fun acc k => acc.insert k
    { b with labels := b.labels.insert u s }
  else b

def addEdge (b : RBranch) (ρ u w : Nat) : RBranch :=
  if u < b.nextNode && w < b.nextNode then
    { b with edges := b.edges.insert (ρ, u, w) }
  else b

/-- Allocate `cnt` fresh `ρ`-successors of `u` labeled with `f` and pairwise unequal. -/
def addMinWitnesses (b : RBranch) (u ρ f cnt : Nat) : RBranch :=
  let base := b.nextNode
  let b1 : RBranch := { b with nextNode := base + cnt }
  let b2 := (List.range cnt).foldl (init := b1) fun acc t =>
    let w := base + t
    { acc with
      labels := acc.labels.alter w fun o => some ((o.getD {}).insert f)
      edges := acc.edges.insert (ρ, u, w) }
  (List.range cnt).foldl (init := b2) fun acc s =>
    (List.range cnt).foldl (init := acc) fun acc t =>
      if s < t then { acc with negs := acc.negs.insert (base + s, base + t) } else acc

/-- Merge node `drop` into `keep` throughout `b` (keeping `b.nextNode`). Only what mentions `drop` changes: a proof can
have thousands of merges, and each is one of two nodes among all (`ore_ont_9540`). -/
def mergeNodes (b : RBranch) (keep drop : Nat) : RBranch :=
  if keep < b.nextNode && keep != drop then
    let remap (x : Nat) : Nat := if x == drop then keep else x
    let labels' := match b.labels[drop]? with
      | none => b.labels
      | some s => (b.labels.erase drop).alter keep fun old => some (s.fold (init := old.getD {}) fun dst k => dst.insert k)
    let movedEdges := b.edges.fold (init := []) fun acc e => if e.2.1 == drop || e.2.2 == drop then e :: acc else acc
    let edges' := movedEdges.foldl (init := b.edges) fun acc e =>
      (acc.erase e).insert (e.1, remap e.2.1, remap e.2.2)
    let movedNegs := b.negs.fold (init := []) fun acc q => if q.1 == drop || q.2 == drop then q :: acc else acc
    let negs' := movedNegs.foldl (init := b.negs) fun acc q => (acc.erase q).insert (remap q.1, remap q.2)
    { labels := labels', edges := edges', negs := negs', nextNode := b.nextNode }
  else b

/-- Build the initial branch with root node `0` carrying `premises`. -/
def ofPremises (premises : Array Nat) : RBranch :=
  let s := premises.foldl (init := ({} : Std.HashSet Nat)) fun acc k => acc.insert k
  { labels := ({} : Std.HashMap Nat (Std.HashSet Nat)).insert 0 s, nextNode := 1 }

/-- Semantic realization of `b` in interpretation `i` under node assignment `env`. -/
structure Realizes (c : CoreTBox p) (i : Interpretation datatypeMap)
    (b : RBranch) (env : Nat → i.Object) : Prop where
  labels : ∀ u s, b.labels[u]? = some s → ∀ k ∈ s, holds i (env u) (c.concept k)
  edges : ∀ ρ u w, (ρ, u, w) ∈ b.edges → holdsOriented i (c.role ρ) (env u) (env w)
  negs : ∀ u w, (u, w) ∈ b.negs → env u ≠ env w
  labelsLt : ∀ u s, b.labels[u]? = some s → u < b.nextNode
  edgesLt : ∀ ρ u w, (ρ, u, w) ∈ b.edges → u < b.nextNode ∧ w < b.nextNode
  negsLt : ∀ u w, (u, w) ∈ b.negs → u < b.nextNode ∧ w < b.nextNode

end RBranch

/-! ### 4. `IntRefute` Proof Tree & Checker -/

/-- Compact refutation proof tree over `CoreTBox p` integer IDs. -/
inductive IntRefute where
  -- Leaves (clashes)
  | clashBot (u j : Nat)
  | clashDual (u j k : Nat)
  | clashSat (u j : Nat)
  | clashNeqSelf (u : Nat)
  | clashIrref (u idx : Nat)
  | clashAsym (u w idx : Nat)
  | clashDisj (u w idx : Nat)
  | clashSelfNeg (u j ρ : Nat)
  | clashDiffInd (u idx : Nat)
  | clashNegObj (u w idx : Nat)
  | clashData (u : Nat) (js : Array Nat)
  -- Linear rules (single subproof)
  | satTransfer (u j : Nat) (ks : Array Nat) (next : IntRefute)
  | addTop (u j : Nat) (next : IntRefute)
  | told (u idx : Nat) (next : IntRefute)
  | conjElim (u j : Nat) (next : IntRefute)
  | conjIntro (u l r k : Nat) (next : IntRefute)
  | disjIntro (u j k : Nat) (isRight : Bool) (next : IntRefute)
  | existIntro (u w ρ f k : Nat) (next : IntRefute)
  | selfIntro (u ρ k : Nat) (next : IntRefute)
  | selfElim (u j ρ : Nat) (next : IntRefute)
  | reflexiveEdge (u idx : Nat) (next : IntRefute)
  | roleSub (u w ρ s : Nat) (next : IntRefute)
  | roleInv (u w ρ : Nat) (next : IntRefute)
  | roleChain (nodes : Array Nat) (roles : Array Nat) (chainIdx : Nat) (next : IntRefute)
  | existsElim (u j : Nat) (next : IntRefute)
  | allElim (u w j ρ : Nat) (next : IntRefute)
  | nomMerge (u w j : Nat) (next : IntRefute)
  | introNom (a : Individual) (j : Nat) (next : IntRefute)
  | aboxClass (u idx : Nat) (next : IntRefute)
  | aboxObj (u w idx : Nat) (next : IntRefute)
  | aboxSame (u idx : Nat) (next : IntRefute)
  | aboxData (u idx : Nat) (isNeg : Bool) (next : IntRefute)
  | dataImpliesStep (u j k : Nat) (next : IntRefute)
  -- Branching rules
  | disjElim (u j : Nat) (left right : IntRefute)
  | choose (u j negJ : Nat) (pos neg : IntRefute)
  | maxMerge (u j : Nat) (ws : Array Nat) (roles : Array Nat)
      (branches : List (Nat × Nat × IntRefute))

def allRange (n : Nat) (f : Nat → Bool) : Bool :=
  allRangeAux f n 0

/-- Check that every pair `a < bIdx < ws.size` is either already unequal in `b.negs`
    or covered by a branch `(ws[a], ws[bIdx], _)` in `branches`. -/
def allMergePairsCovered (b : RBranch) (ws : Array Nat)
    (branches : List (Nat × Nat × IntRefute)) : Bool :=
  allRange ws.size fun a =>
    allRange ws.size fun bIdx =>
      if a < bIdx then
        let wa := ws.getD a 0
        let wb := ws.getD bIdx 0
        b.negs.contains (wa, wb) || b.negs.contains (wb, wa) ||
          branches.any fun br => br.1 == wa && br.2.1 == wb
      else true

mutual

/-- Executable checker verifying that `pf` refutes branch `b`. -/
def checkIntRefute (c : CoreTBox p) (ix : CoreTBox.Index) (st : State)
    (b : RBranch) : IntRefute → Bool
  | .clashBot u j =>
    b.hasLabel u j && match c.concept j with | .bottom => true | _ => false
  | .clashDual u j k =>
    b.hasLabel u j && b.hasLabel u k &&
    (c.table.lookup (c.concept j).dual == some k || c.table.lookup (c.concept k).dual == some j)
  | .clashSat u j =>
    b.hasLabel u j &&
    match st.nodeOf[j]? with
    | some v => decide (v < st.rep.size) && st.clashed.getD v false
    | none => false
  | .clashNeqSelf u =>
    b.negs.contains (u, u)
  | .clashIrref u idx =>
    match c.irreflexive[idx]? with
    | some r => b.edges.contains (r, u, u)
    | none => false
  | .clashAsym u w idx =>
    match c.asymmetric[idx]? with
    | some r => b.edges.contains (r, u, w) && b.edges.contains (r, w, u)
    | none => false
  | .clashDisj u w idx =>
    match c.disjoint[idx]? with
    | some (r₁, r₂) => b.edges.contains (r₁, u, w) && b.edges.contains (r₂, u, w)
    | none => false
  | .clashSelfNeg u j ρ =>
    b.hasLabel u j && b.edges.contains (ρ, u, u) &&
    decide (j < c.table.nodes.size) &&
    match c.table.nodes.getD j .top with
    | .atom (.self r false) => c.table.lookupRole r == some ρ
    | _ => false
  | .clashDiffInd u idx =>
    match c.diffInds[idx]? with
    | some (ja, jb) => b.hasLabel u ja && b.hasLabel u jb
    | none => false
  | .clashNegObj u w idx =>
    match c.negObjAssertions[idx]? with
    | some (r, ja, jb) => b.edges.contains (r, u, w) && b.hasLabel u ja && b.hasLabel w jb
    | none => false
  | .clashData u js =>
    decide (u < b.nextNode) &&
    js.all (fun j => b.hasLabel u j && decide (j < c.table.concepts.size)) &&
    let ds := js.toList.map c.concept
    let csp := mkSubjectsDataCSP p [(0, ds)] []
    csp.isSROIQD && (solveDataCSP csp).isNone
  | .satTransfer u j ks next =>
    b.hasLabel u j &&
    (match st.nodeOf[j]? with
     | some v => decide (v < st.rep.size) && ks.all (st.labels.getD v {}).contains
     | none => false) &&
    checkIntRefute c ix st (b.addLabels u ks) next
  | .addTop u j next =>
    decide (u < b.nextNode) && c.table.lookup .top == some j &&
    checkIntRefute c ix st (b.addLabel u j) next
  | .told u idx next =>
    match c.tbox[idx]? with
    | some (lhs, rhs) =>
      b.hasLabel u lhs && checkIntRefute c ix st (b.addLabel u rhs) next
    | none => false
  | .conjElim u j next =>
    b.hasLabel u j && decide (j < c.table.nodes.size) &&
    match c.table.nodes.getD j .top with
    | .conj l r => checkIntRefute c ix st ((b.addLabel u l).addLabel u r) next
    | _ => false
  | .conjIntro u l r k next =>
    b.hasLabel u l && b.hasLabel u r && decide (k < c.table.nodes.size) &&
    match c.table.nodes.getD k .top with
    | .conj l' r' => l' == l && r' == r && checkIntRefute c ix st (b.addLabel u k) next
    | _ => false
  | .disjIntro u j k isRight next =>
    b.hasLabel u j && decide (k < c.table.nodes.size) &&
    match c.table.nodes.getD k .top with
    | .disj l r =>
      (if isRight then r == j else l == j) && checkIntRefute c ix st (b.addLabel u k) next
    | _ => false
  | .existIntro u w ρ f k next =>
    b.edges.contains (ρ, u, w) && b.hasLabel w f && decide (k < c.table.nodes.size) &&
    match c.table.nodes.getD k .top with
    | .some r f' | .min 1 r f' =>
      (ix.superRoles.getD ρ #[]).contains r && f' == f &&
      checkIntRefute c ix st (b.addLabel u k) next
    | _ => false
  | .selfIntro u ρ k next =>
    b.edges.contains (ρ, u, u) && decide (k < c.table.nodes.size) &&
    match c.table.nodes.getD k .top with
    | .atom (.self r true) =>
      c.table.lookupRole r == some ρ && checkIntRefute c ix st (b.addLabel u k) next
    | _ => false
  | .selfElim u j ρ next =>
    b.hasLabel u j && decide (j < c.table.nodes.size) &&
    match c.table.nodes.getD j .top with
    | .atom (.self r true) =>
      c.table.lookupRole r == some ρ && checkIntRefute c ix st (b.addEdge ρ u u) next
    | _ => false
  | .reflexiveEdge u idx next =>
    decide (u < b.nextNode) &&
    match c.reflexive[idx]? with
    | some r => checkIntRefute c ix st (b.addEdge r u u) next
    | none => false
  | .roleSub u w ρ s next =>
    b.edges.contains (ρ, u, w) && (ix.superRoles.getD ρ #[]).contains s &&
    checkIntRefute c ix st (b.addEdge s u w) next
  | .roleInv u w ρ next =>
    b.edges.contains (ρ, u, w) && decide (ρ < c.table.roles.size) &&
    checkIntRefute c ix st (b.addEdge (ix.inverse.getD ρ ρ) w u) next
  | .roleChain nodes roles chainIdx next =>
    match c.chains[chainIdx]? with
    | none => false
    | some ch =>
      let len := ch.body.size
      nodes.size == len + 1 && roles.size == len &&
      decide (nodes.getD 0 0 < b.nextNode) && decide (nodes.getD len 0 < b.nextNode) &&
      allRange len (fun t =>
        let ρ := roles.getD t 0
        b.edges.contains (ρ, nodes.getD t 0, nodes.getD (t + 1) 0) &&
        (ix.superRoles.getD ρ #[]).contains (ch.body.getD t 0)) &&
      checkIntRefute c ix st (b.addEdge ch.head (nodes.getD 0 0) (nodes.getD len 0)) next
  | .existsElim u j next =>
    b.hasLabel u j && decide (j < c.table.nodes.size) &&
    match c.table.nodes.getD j .top with
    | .some ρ f =>
      checkIntRefute c ix st (b.addMinWitnesses u ρ f 1) next
    | .min cnt ρ f =>
      decide (cnt ≥ 1) && checkIntRefute c ix st (b.addMinWitnesses u ρ f cnt) next
    | _ => false
  | .allElim u w j ρ next =>
    b.hasLabel u j && b.edges.contains (ρ, u, w) && decide (j < c.table.nodes.size) &&
    match c.table.nodes.getD j .top with
    | .all ρ' g' =>
      (ix.superRoles.getD ρ #[]).contains ρ' &&
      checkIntRefute c ix st (b.addLabel w g') next
    | _ => false
  | .nomMerge u w j next =>
    b.hasLabel u j && b.hasLabel w j && decide (j < c.table.concepts.size) &&
    (match c.concept j with | .nom _ true => true | _ => false) &&
    checkIntRefute c ix st (b.mergeNodes u w) next
  | .introNom a j next =>
    c.table.lookup (.nom a true) == some j &&
    let w := b.nextNode
    let b' : RBranch :=
      { b with
        labels := b.labels.alter w fun o => some ((o.getD {}).insert j)
        nextNode := w + 1 }
    checkIntRefute c ix st b' next
  | .aboxClass u idx next =>
    match c.classAssertions[idx]? with
    | some (ja, jc) => b.hasLabel u ja && checkIntRefute c ix st (b.addLabel u jc) next
    | none => false
  | .aboxObj u w idx next =>
    match c.objAssertions[idx]? with
    | some (r, ja, jb) =>
      b.hasLabel u ja && b.hasLabel w jb && checkIntRefute c ix st (b.addEdge r u w) next
    | none => false
  | .aboxSame u idx next =>
    match c.sameInds[idx]? with
    | some (ja, jb) => b.hasLabel u ja && checkIntRefute c ix st (b.addLabel u jb) next
    | none => false
  | .aboxData u idx isNeg next =>
    let arr := if isNeg then c.negDataAssertions else c.dataAssertions
    match arr[idx]? with
    | some (ja, jd) => b.hasLabel u ja && checkIntRefute c ix st (b.addLabel u jd) next
    | none => false
  | .dataImpliesStep u j k next =>
    b.hasLabel u j && decide (j < c.table.concepts.size) && decide (k < c.table.concepts.size) &&
    (match dataLower (c.concept j) with
     | some low => dataImplies p low (c.concept k) == some true
     | none => false) &&
    checkIntRefute c ix st (b.addLabel u k) next
  | .disjElim u j left right =>
    b.hasLabel u j && decide (j < c.table.nodes.size) &&
    match c.table.nodes.getD j .top with
    | .disj l r =>
      checkIntRefute c ix st (b.addLabel u l) left &&
      checkIntRefute c ix st (b.addLabel u r) right
    | _ => false
  | .choose u j negJ pos neg =>
    decide (u < b.nextNode) && decide (j < c.table.concepts.size) &&
    c.table.lookup (c.concept j).dual == some negJ &&
    checkIntRefute c ix st (b.addLabel u j) pos &&
    checkIntRefute c ix st (b.addLabel u negJ) neg
  | .maxMerge u j ws roles branches =>
    b.hasLabel u j && decide (j < c.table.nodes.size) &&
    match c.table.nodes.getD j .top with
    | .max cnt s d =>
      ws.size == cnt + 1 && roles.size == cnt + 1 &&
      allRange (cnt + 1) (fun t =>
        let wt := ws.getD t 0
        let rt := roles.getD t 0
        b.edges.contains (rt, u, wt) &&
        (ix.superRoles.getD rt #[]).contains s &&
        b.hasLabel wt d) &&
      allMergePairsCovered b ws branches &&
      checkMergeBranches c ix st b branches
    | _ => false

def checkMergeBranches (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (b : RBranch) :
    List (Nat × Nat × IntRefute) → Bool
  | [] => true
  | (w₁, w₂, sub) :: rest =>
    checkIntRefute c ix st (b.mergeNodes w₁ w₂) sub &&
    checkMergeBranches c ix st b rest

end

/-- Top-level refutation checker for root premises at node `0`. -/
def checkIntRefuteRoot (c : CoreTBox p) (ix : CoreTBox.Index) (st : State)
    (premises : Array Nat) (pf : IntRefute) : Bool :=
  checkIntRefute c ix st (RBranch.ofPremises premises) pf

end Sabrina.OWL2.SatGraph.Coupled
