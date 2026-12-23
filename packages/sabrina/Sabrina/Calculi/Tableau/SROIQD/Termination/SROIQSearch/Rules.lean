import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQSearch.State
import Proofs.Calculi.Tableau.SROIQD.Termination.Automata
import Proofs.Calculi.Tableau.SROIQD.Termination.BlockedForest
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQOps.Expansion
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQOps.Initial
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQOps.LocalOps
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQOps.Merge
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQSearch.State
import Proofs.Semantics.SROIQD.Semantics

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (PathRegex Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedForest

private local instance : Hashable Concept := ⟨hashConcept⟩

private local instance : LawfulHashable Concept := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

private local instance : Hashable Guard := ⟨fun g => mixHash g.state.hashCode (hashConcept g.filler)⟩

private local instance : LawfulHashable Guard := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

/-! ### 5. Local enrichment rules (labels, TBox, rules, reflexivity, guards) -/

abbrev RoleLanguageLookup (rank : Rank) (p : Problem) :=
  { lookup : OrientedRole → PathRegex // lookup = roleLanguage rank p }

/-- Share lazy compilations for universal restrictions in the problem closure. -/
def buildRoleLanguageLookup (rank : Rank) (p : Problem) : RoleLanguageLookup rank p := by
  let roles := ((sroiqClos p).filterMap fun
    | .all r _ => some r
    | _ => none).eraseDups
  let entries := roles.map fun r => (r, Thunk.mk fun _ => roleLanguage rank p r)
  refine ⟨fun r => match entries.lookup r with
    | some cached => cached.get
    | none => roleLanguage rank p r, ?_⟩
  funext r
  split
  · rename_i cached hit
    obtain ⟨_, _, eqEntries, _⟩ := List.lookup_eq_some_iff.mp hit
    have mem : (r, cached) ∈ entries := by simp [eqEntries]
    obtain ⟨role, _, eqEntry⟩ := List.mem_map.mp mem
    have hr := congrArg Prod.fst eqEntry
    have hc := congrArg Prod.snd eqEntry
    exact (congrArg Thunk.get hc).symm.trans (congrArg (roleLanguage rank p) hr)
  · rfl

/-- Role-automaton transitions computed once per decision. The states are the residuals of
    the role languages of universal restrictions, shared by pointer, so guard comparisons
    usually stop at pointer equality. Each entry is the cached derivative (`Vector.ofFn`). -/
abbrev GuardAdvance := { f : Guard → OrientedRole → List Guard // f = Guard.advance }

private def canonState (states : Array PathRegex) (index : Std.HashMap PathRegex Nat)
    (q : PathRegex) : { q' : PathRegex // q' = q } :=
  match index[q]? with
  | some k =>
    if hk : k < states.size then
      if hq : states[k] = q then ⟨states[k], hq⟩ else ⟨q, rfl⟩
    else ⟨q, rfl⟩
  | none => ⟨q, rfl⟩

private theorem map_canonState (states : Array PathRegex) (index : Std.HashMap PathRegex Nat)
    (l : List PathRegex) : l.map (fun q => (canonState states index q).val) = l := by
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left (fun q _ => (canonState states index q).property)

private def guardAdvanceTable (states : Array PathRegex) (roles : Array OrientedRole) :
    GuardAdvance :=
  let index : Std.HashMap PathRegex Nat :=
    states.toList.zipIdx.foldl (fun m (q, k) => m.insertIfNew q k) {}
  let roleIndex : Std.HashMap OrientedRole Nat :=
    roles.toList.zipIdx.foldl (fun m (r, k) => m.insertIfNew r k) {}
  let rows : Vector (Thunk (Vector (Thunk (List PathRegex)) roles.size)) states.size :=
    Vector.ofFn fun i => Thunk.mk fun _ => Vector.ofFn fun j => Thunk.mk fun _ =>
      (states[i].derivative roles[j]).map fun q => (canonState states index q).val
  ⟨fun g r =>
    match index[g.state]?, roleIndex[r]? with
    | some i, some j =>
      if hi : i < states.size then
        if hj : j < roles.size then
          if hs : states[i] = g.state ∧ roles[j] = r then
            ((rows[i].get)[j].get).map fun state => (⟨state, g.filler⟩ : Guard)
          else g.advance r
        else g.advance r
      else g.advance r
    | _, _ => g.advance r, by
    funext g r
    split
    · split
      · split
        · split
          · rename_i hs
            simp only [rows, Vector.getElem_ofFn, Thunk.get, map_canonState, Fin.getElem_fin]
            rw [Guard.advance, ← hs.1, ← hs.2]
          · rfl
        · rfl
      · rfl
    · rfl⟩

def buildGuardAdvance (rank : Rank) (p : Problem) (languages : RoleLanguageLookup rank p) :
    GuardAdvance :=
  let univRoles := ((sroiqClos p).filterMap fun
    | .all r _ => some r
    | _ => none).eraseDups
  if univRoles.isEmpty then ⟨Guard.advance, rfl⟩
  else
    let states := (univRoles.flatMap fun r =>
      let e := languages.val r
      e :: e.residuals).eraseDups.toArray
    let roles := ((sroiqRoleNames p).eraseDups.flatMap fun r => [(r, false), (r, true)]).toArray
    guardAdvanceTable states roles

def inspectLabels {rank : Rank} {p : Problem} (hsroiqd : p.isSROIQD rank = true)
    (s : SROIQState rank p) (languages : RoleLanguageLookup rank p)
    (labels : ExactLabelIndex s.forest) (guards : GuardIndex s.forest)
    (unblocked : UnblockedIndex s.forest) :
    Inspection rank p s (
      (∀ x, s.forest.reblock.Unblocked x → ∀ a c, .conj a c ∈ s.forest.labels x →
        a ∈ s.forest.labels x ∧ c ∈ s.forest.labels x) ∧
      (∀ x, s.forest.reblock.Unblocked x → ∀ a c, .disj a c ∈ s.forest.labels x →
        a ∈ s.forest.labels x ∨ c ∈ s.forest.labels x) ∧
      (∀ x, s.forest.reblock.Unblocked x → ∀ r c, .all r c ∈ s.forest.labels x →
        (⟨roleLanguage rank p r, c⟩ : Guard) ∈ s.forest.guardLabels x) ∧
      (∀ x, s.forest.reblock.Unblocked x → ∀ r, .self r true ∈ s.forest.labels x →
        s.forest.Edge r x x)) :=
  let b := s.forest
  let pConj : Inspection rank p s (∀ x, b.reblock.Unblocked x → ∀ a c, .conj a c ∈ b.labels x →
      a ∈ b.labels x ∧ c ∈ b.labels x) :=
    inspectNodes fun x =>
      if hux : unblocked.val x then
        (inspectMatch (P := fun q => q.1 ∈ b.labels x ∧ q.2 ∈ b.labels x)
          (b.labels x) (fun | .conj a c => some (a, c) | _ => none) fun d hd q hq =>
          have hd' : .conj q.1 q.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
          let a := q.1
          let c := q.2
          if ha : labels.val x a then
            if hc : labels.val x c then
              .done ⟨labels.contains_iff.mp ha, labels.contains_iff.mp hc⟩
            else
              have hcClos : c ∈ sroiqClos p := sroiqClos_operands (s.within.labels x hd') (by simp [operands, c])
              .step (addLabelStep s x c hcClos (fun hm => hc (labels.contains_iff.mpr hm))
                [.conj a c] (fun _ h => (List.mem_singleton.mp h).symm ▸ hd')
                (fun _ _ _ hp => (hp (.conj a c) (by simp)).2))
          else
            have haClos : a ∈ sroiqClos p := sroiqClos_operands (s.within.labels x hd') (by simp [operands, a])
            .step (addLabelStep s x a haClos (fun hm => ha (labels.contains_iff.mpr hm))
              [.conj a c] (fun _ h => (List.mem_singleton.mp h).symm ▸ hd')
              (fun _ _ _ hp => (hp (.conj a c) (by simp)).1))).mapDone
          fun h _ a c hm => h (.conj a c) hm (a, c) rfl
      else
        .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim
  let pDisj (_ : Unit) : Inspection rank p s (∀ x, b.reblock.Unblocked x → ∀ a c, .disj a c ∈ b.labels x →
      a ∈ b.labels x ∨ c ∈ b.labels x) :=
    inspectNodes fun x =>
      if hux : unblocked.val x then
        (inspectMatch (P := fun q => q.1 ∈ b.labels x ∨ q.2 ∈ b.labels x)
          (b.labels x) (fun | .disj a c => some (a, c) | _ => none) fun d hd q hq =>
          have hd' : .disj q.1 q.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
          let a := q.1
          let c := q.2
          if ha : labels.val x a then
            .done (.inl (labels.contains_iff.mp ha))
          else if hc : labels.val x c then
            .done (.inr (labels.contains_iff.mp hc))
          else
            have haClos : a ∈ sroiqClos p := sroiqClos_operands (s.within.labels x hd') (by simp [operands, a])
            have hcClos : c ∈ sroiqClos p := sroiqClos_operands (s.within.labels x hd') (by simp [operands, c])
            if hna : labels.val x a.dual then
              .step (addLabelStep s x c hcClos (fun hm => hc (labels.contains_iff.mpr hm))
                [.disj a c, a.dual] (by simpa using And.intro hd' (labels.contains_iff.mp hna))
                (fun i _ y hp =>
                  (hp (.disj a c) (by simp)).resolve_left ((holds_dual i y a).mp (hp a.dual (by simp)))))
            else if hnc : labels.val x c.dual then
              .step (addLabelStep s x a haClos (fun hm => ha (labels.contains_iff.mpr hm))
                [.disj a c, c.dual] (by simpa using And.intro hd' (labels.contains_iff.mp hnc))
                (fun i _ y hp =>
                  (hp (.disj a c) (by simp)).resolve_right ((holds_dual i y c).mp (hp c.dual (by simp)))))
            else
              let s1 := stateAddLabel s x a haClos
              let s2 := stateAddLabel s x c hcClos
              .step {
                branches := [s1, s2]
                sound := fun i _ env hreal => by
                  rcases hreal.labels x (.disj a c) hd' with h1 | h2
                  · exact ⟨s1, List.mem_cons_self .., env, addLabel_realizes hreal h1⟩
                  · exact ⟨s2, List.mem_cons_of_mem _ (List.mem_cons_self ..), env, addLabel_realizes hreal h2⟩
                strict := fun b' hb' => by
                  rcases List.mem_cons.mp hb' with rfl | hb'
                  · exact .addLabel x a haClos (fun hm => ha (labels.contains_iff.mpr hm)) rfl
                  · obtain rfl := List.mem_singleton.mp hb'
                    exact .addLabel x c hcClos (fun hm => hc (labels.contains_iff.mpr hm)) rfl
                localRule := some (.binary x.val [.disj a c] a c fun _ _ _ hp =>
                  hp (.disj a c) (by simp)) }).mapDone
          fun h _ a c hm => h (.disj a c) hm (a, c) rfl
      else
        .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim
  let pAll (_ : Unit) : Inspection rank p s (∀ x, b.reblock.Unblocked x → ∀ r c, .all r c ∈ b.labels x →
      (⟨roleLanguage rank p r, c⟩ : Guard) ∈ b.guardLabels x) :=
    inspectNodes fun x =>
      if hux : unblocked.val x then
        (inspectMatch (P := fun q => (⟨roleLanguage rank p q.1, q.2⟩ : Guard) ∈ b.guardLabels x)
          (b.labels x) (fun | .all r c => some (r, c) | _ => none) fun d hd q hq =>
          have hd' : .all q.1 q.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
          let g : Guard := ⟨languages.val q.1, q.2⟩
          have hgEq : g = ⟨roleLanguage rank p q.1, q.2⟩ :=
            congrArg (fun lookup => (⟨lookup q.1, q.2⟩ : Guard)) languages.property
          if hg : guards.val x g then
            .done (hgEq ▸ guards.contains_iff.mp hg)
          else
            have hgIn : g ∈ sroiqGuards rank p :=
              hgEq.symm ▸ sroiq_initial_guard_mem (s.within.labels x hd')
            let next := stateAddGuard s x g hgIn
            .step {
              branches := [next]
              sound := fun i hm env hreal =>
                ⟨next, List.mem_cons_self .., env,
                  addGuard_realizes hreal
                    (hgEq.symm ▸ initial_guard_sound (p.sroiqdInput hsroiqd).regular hm
                      (hreal.labels x (.all q.1 q.2) hd'))⟩
              strict := fun b' hb' => by
                obtain rfl := List.mem_singleton.mp hb'
                exact .addGuard x g hgIn (fun h => hg (guards.contains_iff.mpr h)) rfl }).mapDone
          fun h _ r c hm => h (.all r c) hm (r, c) rfl
      else
        .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim
  let pSelf (_ : Unit) : Inspection rank p s (∀ x, b.reblock.Unblocked x → ∀ r, .self r true ∈ b.labels x →
      b.Edge r x x) :=
    inspectNodes fun x =>
      if hux : unblocked.val x then
        (inspectMatch (b.labels x) (fun | .self r true => some r | _ => none) fun d hd r hr =>
          have hd' : .self r true ∈ b.labels x := by
            cases d with
            | self r' sign => cases sign <;> cases hr; exact hd
            | _ => cases hr
          if he : b.edgeBool r x x then
            .done (edgeBool_iff.mp he)
          else
            have hrn : r.1 ∈ sroiqRoleNames p :=
              (sroiqRoleNames_of_concept (s.within.labels x hd')).2.2.2.2 r true rfl
            let next := stateAddEdge s r x x hrn
              (fun h1 h2 => by rw [h1] at h2; cases h2)
              (fun h1 h2 => by rw [h1] at h2; cases h2)
            .step {
              branches := [next]
              sound := fun i _ env hreal =>
                ⟨next, List.mem_cons_self .., env, addEdge_realizes hreal (hreal.labels x (.self r true) hd')⟩
              strict := fun b' hb' => by
                obtain rfl := List.mem_singleton.mp hb'
                exact .addEdge r x x hrn (.inl rfl) (fun h => he (edgeBool_iff.mpr h)) rfl }).mapDone
          fun h _ r hm => h (.self r true) hm r rfl
      else
        .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim
  ((pConj.andThen fun _ => pDisj ()).andThen fun _ => pAll ()).andThen (fun _ => pSelf ())
    |>.mapDone fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩

/-- The choose rule for qualified at-most restrictions: every `r`-neighbour of a node with
    `≤n r.c` gets `c` or its dual. It runs last in the sweep, after the deterministic rules,
    upper-bound merging and witness generation, so it splits only once nothing else applies. -/
def inspectMaxQual {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (labels : ExactLabelIndex s.forest) (unblocked : UnblockedIndex s.forest) :
    Inspection rank p s (∀ x, s.forest.reblock.Unblocked x → ∀ n r c, .max n r c ∈ s.forest.labels x →
      ∀ y, s.forest.Edge r x y → c ∈ s.forest.labels y ∨ c.dual ∈ s.forest.labels y) :=
  let b := s.forest
  inspectNodes fun x =>
    if hux : unblocked.val x then
      (inspectMatch (P := fun q => ∀ y, b.Edge q.2.1 x y → q.2.2 ∈ b.labels y ∨ q.2.2.dual ∈ b.labels y)
        (b.labels x) (fun | .max n r c => some (n, r, c) | _ => none) fun d hd q hq =>
        have hd' : .max q.1 q.2.1 q.2.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
        let r := q.2.1
        let c := q.2.2
        inspectNodes (P := fun y => b.Edge r x y → c ∈ b.labels y ∨ c.dual ∈ b.labels y) fun y =>
          if he : b.edgeBool r x y then
            if h1 : labels.val y c then
              .done fun _ => .inl (labels.contains_iff.mp h1)
            else if h2 : labels.val y c.dual then
              .done fun _ => .inr (labels.contains_iff.mp h2)
            else
              have hc1 : c ∈ sroiqClos p := sroiqClos_operands (s.within.labels x hd') (by simp [operands, c])
              have hc2 : c.dual ∈ sroiqClos p := sroiqClos_operands (s.within.labels x hd') (by simp [operands, c])
              let s1 := stateAddLabel s y c hc1
              let s2 := stateAddLabel s y c.dual hc2
              .step {
                branches := [s1, s2]
                sound := fun i _ env hreal => by
                  rcases holds_or_dual i (env y) c with h | h
                  · exact ⟨s1, List.mem_cons_self .., env, addLabel_realizes hreal h⟩
                  · exact ⟨s2, List.mem_cons_of_mem _ (List.mem_cons_self ..), env, addLabel_realizes hreal h⟩
                strict := fun b' hb' => by
                  rcases List.mem_cons.mp hb' with rfl | hb'
                  · exact .addLabel y c hc1 (fun hm => h1 (labels.contains_iff.mpr hm)) rfl
                  · obtain rfl := List.mem_singleton.mp hb'
                    exact .addLabel y c.dual hc2 (fun hm => h2 (labels.contains_iff.mpr hm)) rfl
                localRule := some (.split p y.val c) }
          else
            .done fun h => (he (edgeBool_iff.mpr h)).elim).mapDone fun h _ n r c hm y hy =>
        h (.max n r c) hm (n, r, c) rfl y hy
    else
      .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim

private def forceTBoxLabel {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (index : ExactLabelIndex s.forest)
    (x : s.forest.Node) (q : Inclusion) (hq : q ∈ p.tbox)
    (hsub : q.sub.dual ∉ s.forest.labels x) (hsup : q.sup ∉ s.forest.labels x) :
    Option (ExplainedStep rank p s) :=
  have ⟨hc1, hc2⟩ := tbox_mem_sroiqClos hq
  if hNotSup : index.val x q.sup.dual then
    some (addLabelStep s x q.sub.dual hc1 hsub
      [q.sup.dual] (fun _ h => (List.mem_singleton.mp h).symm ▸ index.contains_iff.mp hNotSup)
      (fun i hm y hp => (holds_dual i y q.sub).mpr fun sub =>
        (holds_dual i y q.sup).mp (hp _ (by simp)) (hm.tbox q hq y sub)))
  else if let some support := q.sub.triggeringPremises (index.val x) then
    some (addLabelStep s x q.sup hc2 hsup
      support.val (fun c hc => index.contains_iff.mp (support.property.1 c hc))
      (fun i hm y hp => hm.tbox q hq y (support.property.2 i y hp)))
  else none

structure ForcedTBoxIndex (p : Problem) where
  unconditional : List { q : Inclusion // q ∈ p.tbox } := []
  byLabel : Std.HashMap Concept (List { q : Inclusion // q ∈ p.tbox }) := {}

-- Index direct and absorbable antecedents and negated consequents. Every
-- candidate still needs label membership proofs before it can force a step.
def buildForcedTBoxIndex (p : Problem) : ForcedTBoxIndex p := Id.run do
  let mut idx : ForcedTBoxIndex p := {}
  for entry in p.tbox.attach do
    let q := entry.val
    let premises := q.sub.absorptionPremises
    if premises == some [] then
      idx := {idx with unconditional := entry :: idx.unconditional}
    let triggers := q.sub :: q.sup.dual :: ((premises.bind List.head?).toList)
    for c in eraseConceptDups triggers do
      idx := {idx with byLabel := idx.byLabel.insert c (entry :: idx.byLabel.getD c [])}
  return idx

private abbrev FillerImplication (p : Problem) (sub sup : Concept) :=
  { _witness : Unit // ∀ (i : Interpretation datatypeMap), p.Models i → ∀ x : i.Object,
    holds i x sub → holds i x sup }

private abbrev AtomicSuperclass (p : Problem) (start : IRI) :=
  { name : IRI // ∀ (i : Interpretation datatypeMap), p.Models i → ∀ x : i.Object,
    holds i x (.lit start true) → holds i x (.lit name true) }

/-- Look for a path of told atomic inclusions. Every queued class carries its implication
    from the starting class. Exhausting the traversal leaves the regular tableau rules in use. -/
private def atomicFillerImplication? {p : Problem} (idx : ForcedTBoxIndex p) (start target : IRI) :
    Option (FillerImplication p (.lit start true) (.lit target true)) :=
  let rec visit : Nat → List (AtomicSuperclass p start) → Std.HashSet IRI →
      Option (FillerImplication p (.lit start true) (.lit target true))
    | 0, _, _ | _, [], _ => none
    | fuel + 1, current :: pending, seen =>
      if hit : current.val = target then
        some ⟨(), by simpa only [hit] using current.property⟩
      else if seen.contains current.val then
        visit fuel pending seen
      else
        let successors : List (AtomicSuperclass p start) :=
          (idx.byLabel.getD (.lit current.val true) []).filterMap fun entry =>
            match hsub : entry.val.sub, hsup : entry.val.sup with
            | .lit source true, .lit targetName true =>
              if same : source = current.val then
                some ⟨targetName, fun i hm x hx => by
                  have h := hm.tbox entry.val entry.property x
                  rw [hsub, hsup, same] at h
                  exact h (current.property i hm x hx)⟩
              else none
            | _, _ => none
        visit fuel (successors ++ pending) (seen.insert current.val)
  visit (p.tbox.length + 1) [⟨start, fun _ _ _ h => h⟩] {}

private def countingFillerImplication? {p : Problem} (idx : ForcedTBoxIndex p) (sub sup : Concept) :
    Option (FillerImplication p sub sup) :=
  if eq : sub = sup then some ⟨(), fun _ _ _ h => eq ▸ h⟩
  else match sub, sup with
    | _, .top => some ⟨(), fun _ _ _ _ => trivial⟩
    | .lit a true, .lit b true => atomicFillerImplication? idx a b
    | _, _ => none

/-- Conflicting bounds on the same role can close the node before creating successors.
    The explanation needs only the two labels, so it is valid in earlier search states
    whenever those same labels already hold there. -/
def countingClash? {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (idx : ForcedTBoxIndex p) : Option (ExplainedStep rank p s) := do
  let clash ← (List.finRange (s.forest.size + 1)).findSome? fun x =>
    let labels := s.forest.labels x
    labels.findSome? fun
      | .min lower r sub => labels.findSome? fun
        | .max upper t sup => do
          if bounds : t = r ∧ upper < lower then
            let implied ← countingFillerImplication? idx sub sup
            return {
              node := x.val
              premises := [.min lower r sub, .max upper t sup]
              sound := fun i hm obj facts => by
                have hmin : AtLeast lower (fun y => holdsOriented i r obj y ∧ holds i y sub) :=
                  facts (.min lower r sub) (by simp)
                have hmax : ¬ AtLeast (upper + 1) (fun y => holdsOriented i t obj y ∧ holds i y sup) :=
                  facts (.max upper t sup) (by simp)
                obtain ⟨ws, hlen, hnd, hmem⟩ := hmin
                apply hmax
                refine ⟨ws.take (upper + 1), by simp [hlen, Nat.min_eq_left (by omega : upper + 1 ≤ lower)],
                  hnd.sublist (List.take_sublist _ _), ?_⟩
                intro y hy
                obtain ⟨hedge, hfiller⟩ := hmem y (List.mem_of_mem_take hy)
                exact ⟨bounds.1.symm ▸ hedge, implied.property i hm y hfiller⟩ }
          else none
        | _ => none
      | _ => none
  let checked ← s.forest.checkNodeClash clash
  return closeStep checked.property (some clash)

/-- Lazy unfolding test: a positive named conjunct of `q.sub` is absent at `x`. -/
def lazySkips {b : BlockedForest} (index : ExactLabelIndex b) (x : b.Node) (q : Inclusion) :
    Bool :=
  q.sub.lazyTriggers.any fun a => !index.val x (.lit a true)

private theorem lazySkips_spec {b : BlockedForest} {index : ExactLabelIndex b} {x : b.Node}
    {q : Inclusion} (h : lazySkips index x q = true) :
    ∃ a ∈ q.sub.lazyTriggers, Concept.lit a true ∉ b.labels x := by
  obtain ⟨a, ha, hn⟩ := List.any_eq_true.mp h
  refine ⟨a, ha, fun hm => ?_⟩
  rw [index.contains_iff.mpr hm] at hn
  cases hn

private def inspectForcedTBox {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (unblocked : s.forest.Node → Bool) (idx : ForcedTBoxIndex p)
    (index : ExactLabelIndex s.forest) :
    Option (ExplainedStep rank p s) := Id.run do
  let b := s.forest
  for x in List.finRange (b.size + 1) do
    if unblocked x then
      let force (entry : { q : Inclusion // q ∈ p.tbox }) : Option (ExplainedStep rank p s) :=
        let ⟨q, hq⟩ := entry
        if hsub : index.val x q.sub.dual then none
        else if hsup : index.val x q.sup then none
        else if lazySkips index x q then none
        else
          forceTBoxLabel s index x q hq (fun h => hsub (index.contains_iff.mpr h))
            (fun h => hsup (index.contains_iff.mpr h))
      if let some step := idx.unconditional.findSome? force then return some step
      for label in b.labels x do
        if let some step := (idx.byLabel.getD label []).findSome? force then return some step
  return none

/-- TBox inclusions by their first lazy trigger. A node only needs the inclusions whose
    first trigger it holds, plus the untriggered ones. -/
structure TriggerIndex (p : Problem) where
  untriggered : List { q : Inclusion // q ∈ p.tbox }
  buckets : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox })
  complete : ∀ q (hq : q ∈ p.tbox),
    (q.sub.lazyTriggers = [] → ⟨q, hq⟩ ∈ untriggered) ∧
    (∀ a rest, q.sub.lazyTriggers = a :: rest → ⟨q, hq⟩ ∈ buckets.getD a [])

private def triggerStep {p : Problem} (m : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox }))
    (e : { q : Inclusion // q ∈ p.tbox }) : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox }) :=
  match e.1.sub.lazyTriggers with
  | [] => m
  | a :: _ => m.insert a (e :: m.getD a [])

private theorem triggerStep_mono {p : Problem} (m : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox }))
    (e e' : { q : Inclusion // q ∈ p.tbox }) (k : IRI) (h : e' ∈ m.getD k []) :
    e' ∈ (triggerStep m e).getD k [] := by
  unfold triggerStep
  split
  · exact h
  · rename_i a _ _
    rw [Std.HashMap.getD_insert]
    split
    · rename_i hak
      have : a = k := beq_iff_eq.mp hak
      subst this
      exact List.mem_cons_of_mem _ h
    · exact h

private theorem triggerFold_mono {p : Problem} :
    ∀ (xs : List { q : Inclusion // q ∈ p.tbox }) (m : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox }))
      (e' : { q : Inclusion // q ∈ p.tbox }) (k : IRI), e' ∈ m.getD k [] →
      e' ∈ (xs.foldl triggerStep m).getD k []
  | [], _, _, _, h => h
  | e :: rest, m, e', k, h => triggerFold_mono rest (triggerStep m e) e' k (triggerStep_mono m e e' k h)

private theorem triggerFold_complete {p : Problem} :
    ∀ (xs : List { q : Inclusion // q ∈ p.tbox }) (m : Std.HashMap IRI (List { q : Inclusion // q ∈ p.tbox })),
      ∀ e ∈ xs, ∀ a rest, e.1.sub.lazyTriggers = a :: rest → e ∈ (xs.foldl triggerStep m).getD a []
  | [], _, _, he, _, _, _ => absurd he (List.not_mem_nil)
  | e :: rest, m, e', he', a, r, ht => by
    rcases List.mem_cons.mp he' with rfl | hin
    · apply triggerFold_mono rest
      unfold triggerStep
      rw [ht]
      simp only
      rw [Std.HashMap.getD_insert]
      simp
    · exact triggerFold_complete rest (triggerStep m e) e' hin a r ht

def buildTriggerIndex (p : Problem) : TriggerIndex p where
  untriggered := p.tbox.attach.filter fun e => e.1.sub.lazyTriggers.isEmpty
  buckets := p.tbox.attach.foldl triggerStep {}
  complete := fun q hq =>
    ⟨fun h => List.mem_filter.mpr ⟨List.mem_attach _ _, by simp [h]⟩,
     fun a rest h => triggerFold_complete _ {} ⟨q, hq⟩ (List.mem_attach _ _) a rest h⟩

def litTrue? : Concept → Option IRI
  | .lit a true => some a
  | _ => none

/-- One TBox inclusion at one unblocked node: satisfied, lazily skipped, forced, or split. -/
private def inspectInclusionAt {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (index : ExactLabelIndex s.forest) (q : Inclusion) (hq : q ∈ p.tbox) (x : s.forest.Node) :
    Inspection rank p s (q.sub.dual ∈ s.forest.labels x ∨ q.sup ∈ s.forest.labels x ∨
      ∃ a ∈ q.sub.lazyTriggers, Concept.lit a true ∉ s.forest.labels x) :=
  if h1 : index.val x q.sub.dual then
    .done (.inl (index.contains_iff.mp h1))
  else if h2 : index.val x q.sup then
    .done (.inr (.inl (index.contains_iff.mp h2)))
  -- Lazy unfolding: an absent positive named conjunct makes `q.sub` false here.
  else if h3 : lazySkips index x q then
    .done (.inr (.inr (lazySkips_spec h3)))
  else
    let hsub := fun hm => h1 (index.contains_iff.mpr hm)
    let hsup := fun hm => h2 (index.contains_iff.mpr hm)
    if let some step := forceTBoxLabel s index x q hq hsub hsup then
      .step step
    else
      have ⟨hc1, hc2⟩ := tbox_mem_sroiqClos hq
      let s1 := stateAddLabel s x q.sub.dual hc1
      let s2 := stateAddLabel s x q.sup hc2
      .step {
        branches := [s1, s2]
        sound := fun i hm env hreal => by
          rcases holds_or_dual i (env x) q.sub with hsub | hdual
          · exact ⟨s2, List.mem_cons_of_mem _ (List.mem_cons_self ..), env,
              addLabel_realizes hreal (hm.tbox q hq (env x) hsub)⟩
          · exact ⟨s1, List.mem_cons_self .., env, addLabel_realizes hreal hdual⟩
        strict := fun b' hb' => by
          rcases List.mem_cons.mp hb' with rfl | hb'
          · exact .addLabel x q.sub.dual hc1 hsub rfl
          · obtain rfl := List.mem_singleton.mp hb'
            exact .addLabel x q.sup hc2 hsup rfl
        localRule := some (.gci x.val q hq) }

def inspectTBox {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (forced : ForcedTBoxIndex p) (triggers : TriggerIndex p) (index : ExactLabelIndex s.forest)
    (unblocked : UnblockedIndex s.forest) :
    Inspection rank p s (∀ q ∈ p.tbox, ∀ x, s.forest.reblock.Unblocked x →
      q.sub.dual ∈ s.forest.labels x ∨ q.sup ∈ s.forest.labels x ∨
      ∃ a ∈ q.sub.lazyTriggers, Concept.lit a true ∉ s.forest.labels x) :=
  let b := s.forest
  let Concl := fun (q : Inclusion) (x : b.Node) =>
    q.sub.dual ∈ b.labels x ∨ q.sup ∈ b.labels x ∨
      ∃ a ∈ q.sub.lazyTriggers, Concept.lit a true ∉ b.labels x
  -- Node-major sweep: per node, the untriggered inclusions and those whose first
  -- trigger is one of the node's atoms. Every other inclusion is lazily satisfied.
  let inspect := inspectNodes (P := fun x => b.reblock.Unblocked x → ∀ q ∈ p.tbox, Concl q x)
    fun x =>
      if hux : unblocked.val x then
        let untrig := inspectList (P := fun e : { q : Inclusion // q ∈ p.tbox } => Concl e.1 x)
          triggers.untriggered fun e _ => inspectInclusionAt s index e.1 e.2 x
        let atoms := (b.labels x).filterMap litTrue?
        let trig := inspectList (P := fun a => ∀ e ∈ triggers.buckets.getD a [], Concl e.1 x) atoms
          fun a _ => inspectList (P := fun e : { q : Inclusion // q ∈ p.tbox } => Concl e.1 x)
            (triggers.buckets.getD a []) fun e _ => inspectInclusionAt s index e.1 e.2 x
        (untrig.andThen fun _ => trig).mapDone fun ⟨hu, ht⟩ _ q hq => by
          rcases hlt : q.sub.lazyTriggers with _ | ⟨a, rest⟩
          · exact hu ⟨q, hq⟩ ((triggers.complete q hq).1 hlt)
          · by_cases hm : Concept.lit a true ∈ b.labels x
            · exact ht a (List.mem_filterMap.mpr ⟨_, hm, rfl⟩) ⟨q, hq⟩
                ((triggers.complete q hq).2 a rest hlt)
            · exact .inr (.inr ⟨a, by rw [hlt]; exact List.mem_cons_self .., hm⟩)
      else
        .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim
  -- Only scan for additional forced labels when the ordinary sweep would split.
  match inspect with
  | .step t =>
    if t.branches.length == 2 then .step ((inspectForcedTBox s unblocked.val forced index).getD t)
    else .step t
  | .done done => .done fun q hq x hu => done x hu q hq

def inspectRules {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (edges : {es // es = storedEdges s.forest}) :
    Inspection rank p s (∀ q ∈ p.rules, ∀ x y, s.forest.Edge q.1 x y → s.forest.Edge q.2 x y) :=
  let b := s.forest
  (inspectList (P := fun q : OrientedRole × OrientedRole =>
      ∀ e ∈ edges.val, e.2.2 = q.1 → b.Edge q.2 e.1 e.2.1) p.rules fun q hq =>
    inspectList (P := fun (x, y, r) => r = q.1 → b.Edge q.2 x y)
      edges.val fun (x, y, r) he =>
        if hr : r = q.1 then
          if h2 : b.edgeBool q.2 x y then
            .done fun _ => edgeBool_iff.mp h2
          else
            have he1 : b.Edge q.1 x y := hr ▸ mem_storedEdges.mp (edges.property ▸ he)
            have hrn : q.2.1 ∈ sroiqRoleNames p := (sroiqRoleNames_of_rule hq).2
            let next := stateAddEdge s q.2 x y hrn
              (fun hxf hyt hp => s.geom.toRootBound x (q.1, y) (edge_toRoot_left he1 hxf hyt hp))
              (fun hxt hyf hp => s.geom.toRootBound y (converse q.1, x) (edge_toRoot_right he1 hxt hyf hp))
            .step {
              branches := [next]
              sound := fun i hm env hreal =>
                ⟨next, List.mem_cons_self .., env,
                  addEdge_realizes hreal (hm.rules q hq (env x) (env y) (hreal.edges q.1 x y he1))⟩
              strict := fun b' hb' => by
                obtain rfl := List.mem_singleton.mp hb'
                exact .addEdge q.2 x y hrn (edge_admissible_of_edge he1)
                  (fun h => h2 (edgeBool_iff.mpr h)) rfl }
        else
          .done fun h => (hr h).elim).mapDone
    fun h q hq x y he => h q hq (x, y, q.1) (edges.property.symm ▸ mem_storedEdges.mpr he) rfl

def inspectReflexive {rank : Rank} {p : Problem} (s : SROIQState rank p) :
    Inspection rank p s (∀ r ∈ p.chars.reflexive, ∀ x, s.forest.Edge (r, false) x x) :=
  let b := s.forest
  inspectList p.chars.reflexive fun r hr =>
    inspectNodes fun x =>
      if he : b.edgeBool (r, false) x x then
        .done (edgeBool_iff.mp he)
      else
        have hrn : r ∈ sroiqRoleNames p := sroiqRoleNames_of_refl hr
        let next := stateAddEdge s (r, false) x x hrn
          (fun h1 h2 => by rw [h1] at h2; cases h2)
          (fun h1 h2 => by rw [h1] at h2; cases h2)
        .step {
          branches := [next]
          sound := fun i hm env hreal =>
            ⟨next, List.mem_cons_self .., env, addEdge_realizes hreal (hm.reflexive r hr (env x))⟩
          strict := fun b' hb' => by
            obtain rfl := List.mem_singleton.mp hb'
            exact .addEdge (r, false) x x hrn (.inl rfl) (fun h => he (edgeBool_iff.mpr h)) rfl }

def inspectGuardSteps {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (edges : {es // es = storedEdges s.forest}) (adv : GuardAdvance) (guards : GuardIndex s.forest) :
    Inspection rank p s (∀ x y r, s.forest.Edge r x y →
      ∀ g ∈ s.forest.guardLabels x, ∀ k ∈ g.advance r, k ∈ s.forest.guardLabels y) :=
  let b := s.forest
  (inspectList (P := fun (x, y, r) =>
      ∀ g ∈ b.guardLabels x, ∀ k ∈ g.advance r, k ∈ b.guardLabels y)
    edges.val fun (x, y, r) he =>
      (inspectList (b.guardLabels x) fun g hg =>
        (inspectList (adv.val g r) fun k hk' =>
          have hk : k ∈ g.advance r := adv.property ▸ hk'
          if hky : guards.val y k then
            .done (guards.contains_iff.mp hky)
          else
            have hkIn : k ∈ sroiqGuards rank p := sroiq_guards_closed (s.within.guards x hg) r hk
            let next := stateAddGuard s y k hkIn
            .step {
              branches := [next]
              sound := fun i _ env hreal =>
                ⟨next, List.mem_cons_self .., env,
                  addGuard_realizes hreal
                    (guard_step_sound (hreal.guards x g hg)
                      (hreal.edges r x y (mem_storedEdges.mp (edges.property ▸ he))) hk)⟩
              strict := fun b' hb' => by
                obtain rfl := List.mem_singleton.mp hb'
                exact .addGuard y k hkIn (fun h => hky (guards.contains_iff.mpr h)) rfl }).mapDone
          fun h k hk => h k (adv.property.symm ▸ hk))).mapDone
    fun h x y r he g hg k hk => h (x, y, r) (edges.property.symm ▸ mem_storedEdges.mpr he) g hg k hk

def inspectGuardAccept {rank : Rank} {p : Problem} (s : SROIQState rank p) :
    Inspection rank p s (∀ x, ∀ g ∈ s.forest.guardLabels x,
      g.state.nullable = true → g.filler ∈ s.forest.labels x) :=
  let b := s.forest
  let labels := buildExactLabelIndex b
  inspectNodes fun x =>
    inspectList (b.guardLabels x) fun g hg =>
      if hnull : g.state.nullable = true then
        if hf : labels.val x g.filler then
          .done fun _ => labels.contains_iff.mp hf
        else
          have hfClos : g.filler ∈ sroiqClos p := sroiq_guard_filler_mem (s.within.guards x hg)
          let next := stateAddLabel s x g.filler hfClos
          .step {
            branches := [next]
            sound := fun i _ env hreal =>
              ⟨next, List.mem_cons_self .., env,
                addLabel_realizes hreal (guard_accept_sound (hreal.guards x g hg) hnull)⟩
            strict := fun b' hb' => by
              obtain rfl := List.mem_singleton.mp hb'
              exact .addLabel x g.filler hfClos (fun h => hf (labels.contains_iff.mpr h)) rfl }
      else
        .done fun h => (hnull h).elim

/-! ### 6. The NN-rule (`inspectNN`) -/

private def nnMergeBranches {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (x y : s.forest.Node) (r : OrientedRole) (c : Concept)
    (ts : List s.forest.Node) (hm : (x, r, c, ts) ∈ s.forest.nnBounds)
    (hy_nr : s.forest.isRoot y = false)
    (hdepthSum : s.forest.depth y + s.forest.nomLevel x ≤ sroiqMaxDepth rank p) :
    (xs : List s.forest.Node) → (∀ o ∈ xs, o ∈ ts) →
    { bs : List (SROIQState rank p) //
      (∀ o ∈ xs, ¬ s.forest.RecordedDistinct o y →
        ∃ next ∈ bs, ∀ i env, s.forest.Realizes i env → env o = env y →
          ∃ env', next.forest.Realizes i env') ∧
      (∀ next ∈ bs, SROIQStrictStep rank p s.forest next.forest) }
  | [], _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | o :: xs, hsub =>
    let tail := nnMergeBranches s x y r c ts hm hy_nr hdepthSum xs (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
    if hrec : s.forest.recordedDistinctBool o y then
      ⟨tail.1,
        fun w hw hnot => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact (hnot (recordedDistinctBool_iff.mp hrec)).elim
          · exact tail.2.1 w hw' hnot,
        tail.2.2⟩
    else
      have hoMem : o ∈ ts := hsub o (List.mem_cons_self ..)
      have ⟨hor, holvl⟩ := (s.forest.nnBounds_valid _ hm).2 o hoMem
      have hy0 : y ≠ 0 := fun h => by rw [h, s.forest.root0] at hy_nr; cases hy_nr
      have hoy : o ≠ y := fun h => by rw [h, hy_nr] at hor; cases hor
      have hk : o ∈ s.forest.retained y := retained_of_isRoot hor hoy
      have hvalid : s.forest.MergeValid o y := .inl ⟨hor, fun h => by rw [hy_nr] at h; cases h⟩
      have hbr : s.forest.isRoot o = true → s.forest.isRoot y = false →
          s.forest.isRoot (s.forest.parent y) = false → s.forest.parent (s.forest.parent y) ≠ o →
          s.forest.depth (s.forest.parent y) + s.forest.nomLevel o ≤ sroiqMaxDepth rank p := fun _ _ _ _ => by
        have hch : s.forest.Child (s.forest.parent y) y := ⟨hy_nr, rfl⟩
        have hdp := depth_child hch
        dsimp only at holvl
        omega
      let next := stateMerge s o y hy0 hk hvalid hbr
      ⟨next :: tail.1,
        fun w hw hnot => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨next, List.mem_cons_self .., fun i env hreal heq =>
              ⟨_, mergeForest_realizes hreal hy0 hk hvalid heq⟩⟩
          · obtain ⟨b', hb', hsound⟩ := tail.2.1 w hw' hnot
            exact ⟨b', List.mem_cons_of_mem _ hb', hsound⟩,
        fun b' hb' => by
          rcases List.mem_cons.mp hb' with rfl | hb'
          · exact .blockableMerge o y hy0 hk hvalid hy_nr
              (fun h => hrec (recordedDistinctBool_iff.mpr h)) rfl
          · exact tail.2.2 b' hb'⟩

def inspectNN {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (unblocked : UnblockedIndex s.forest) :
    Inspection rank p s (∀ x, s.forest.isRoot x = true →
      ∀ n r c, .max n r c ∈ s.forest.labels x →
      ∀ y, s.forest.reblock.Unblocked y → s.forest.isRoot y = false → s.forest.parent y ≠ x →
      s.forest.Edge r x y → c ∉ s.forest.labels y) :=
  let b := s.forest
  inspectNodes fun x =>
    if hxr : b.isRoot x = true then
      (inspectMatch (P := fun q =>
          ∀ y, b.reblock.Unblocked y → b.isRoot y = false → b.parent y ≠ x →
            b.Edge q.2.1 x y → q.2.2 ∉ b.labels y)
        (b.labels x) (fun | .max n r c => some (n, r, c) | _ => none) fun d hd q hq =>
        have hd' : .max q.1 q.2.1 q.2.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
        let n := q.1
        let r := q.2.1
        let c := q.2.2
        inspectNodes fun y =>
          if hcond : unblocked.val y = true ∧ b.isRoot y = false ∧ b.parent y ≠ x ∧
              b.edgeBool r x y = true ∧ (b.labels y).contains c = true then
            have hy_nr : b.isRoot y = false := hcond.2.1
            have hpy : b.parent y ≠ x := hcond.2.2.1
            have hed : b.Edge r x y := edgeBool_iff.mp hcond.2.2.2.1
            have hcy : c ∈ b.labels y := List.contains_iff_mem.mp hcond.2.2.2.2
            have htr : (converse r, x) ∈ b.toRoot y := edge_toRoot_right hed hxr hy_nr hpy
            have hdepthSum : b.depth y + b.nomLevel x ≤ sroiqMaxDepth rank p := s.geom.toRootBound y _ htr
            let pred (e : b.Node × OrientedRole × Concept × List b.Node) : Bool :=
              e.1 == x && e.2.1 == r && e.2.2.1 == c
            match hfind : b.nnBounds.find? pred with
            | some e =>
              have hm0 : e ∈ b.nnBounds := List.mem_of_find?_eq_some hfind
              have heq : pred e = true := List.find?_some (p := pred) hfind
              have hm : (x, r, c, e.2.2.2) ∈ b.nnBounds := by
                simp only [pred, Bool.and_eq_true, beq_iff_eq] at heq
                rcases e with ⟨u, s', d', ts⟩
                simp only at heq
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
                exact hm0
              let res := nnMergeBranches s x y r c e.2.2.2 hm hy_nr hdepthSum e.2.2.2 (fun _ h => h)
              .step {
                branches := res.1
                sound := fun i _ env hreal => by
                  obtain ⟨o, ho, heqo⟩ := hreal.nnBounds (x, r, c, e.2.2.2) hm (env y)
                    (hreal.edges r x y hed) (hreal.labels y c hcy)
                  have hnotRec : ¬ b.RecordedDistinct o y := fun hrec => by
                    rcases hrec with h | h
                    · exact hreal.unequal o y h heqo.symm
                    · exact hreal.unequal y o h heqo
                  obtain ⟨next, hmem, hmk⟩ := res.2.1 o ho hnotRec
                  exact ⟨next, hmem, hmk i env hreal heqo.symm⟩
                strict := res.2.2 }
            | none =>
              have hnoNN : ¬ b.HasNNBound x (.max n r c) := by
                rintro ⟨ts, hts⟩
                have hbad := List.find?_eq_none.mp hfind (x, r, c, ts) hts
                simp [pred] at hbad
              if hn0 : n = 0 then
                .step (closeStep fun i _ env hreal => by
                  have hmax := hreal.labels x (.max n r c) hd'
                  rw [hn0] at hmax
                  exact hmax ⟨[env y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun z hz => by
                    obtain rfl := List.mem_singleton.mp hz
                    exact ⟨hreal.edges r x y hed, hreal.labels y c hcy⟩⟩)
              else
                have hch : b.Child (b.parent y) y := ⟨hy_nr, rfl⟩
                have hdy : b.depth y = b.depth (b.parent y) + 1 := depth_child hch
                have hlvl : b.nomLevel x + 1 ≤ sroiqMaxDepth rank p := by omega
                have hmaxClos : .max n r c ∈ sroiqClos p := s.within.labels x hd'
                have hrn : r.1 ∈ sroiqRoleNames p := edge_role_within s.within.roles hed
                have hcClos : c ∈ sroiqClos p := s.within.labels y hcy
                let ms := (List.range n).map (· + 1)
                let branches := ms.map fun m => stateAppendNNRoots s m x hxr r c hrn hcClos hlvl
                .step {
                  branches := branches
                  sound := fun i _ env hreal => by
                    let P (z : i.Object) : Prop := holdsOriented i r (env x) z ∧ holds i z c
                    have h1 : AtLeast 1 P := ⟨[env y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun z hz => by
                      obtain rfl := List.mem_singleton.mp hz
                      exact ⟨hreal.edges r x y hed, hreal.labels y c hcy⟩⟩
                    have hmax : ¬ AtLeast (n + 1) P := hreal.labels x (.max n r c) hd'
                    obtain ⟨m, hm1, hm2, ws, hlen, hnd, hsp, hcov⟩ := exists_maximal_witnesses h1 hmax
                    have hmMem : m ∈ ms := List.mem_map.mpr ⟨m - 1, List.mem_range.mpr (by omega), by omega⟩
                    refine ⟨stateAppendNNRoots s m x hxr r c hrn hcClos hlvl,
                      List.mem_map.mpr ⟨m, hmMem, rfl⟩, ?_⟩
                    exact appendNNRoots_realizes hreal hxr hlen hnd hsp
                      (fun z hz1 hz2 => hcov z ⟨hz1, hz2⟩)
                  strict := fun b' hb' => by
                    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hb'
                    exact .nnExpand m x hxr r c n hmaxClos hnoNN hlvl rfl }
          else
            .done fun huy hynr hpy hed hcy =>
              hcond ⟨unblocked.isUnblocked.mpr huy, hynr, hpy, edgeBool_iff.mpr hed,
                List.contains_iff_mem.mpr hcy⟩).mapDone fun h _ n r c hm y huy hynr hpy hed hcy =>
        h (.max n r c) hm (n, r, c) rfl y huy hynr hpy hed hcy
    else
      .done fun h => (hxr h).elim

/-! ### 7. Qualified upper-bound merging (`inspectUpperBounds`) -/

private theorem neighbor_of_blockable_cases {b : BlockedForest} {r : OrientedRole}
    {x w : b.Node} (hx : b.isRoot x = false) (he : b.Edge r x w) :
    (b.isRoot w = true ∧ (w = b.parent x ∨ (r, w) ∈ b.toRoot x)) ∨
    (b.isRoot w = false ∧ (w = x ∨ w = b.parent x ∨ b.Child x w)) := by
  rcases he with ⟨rfl, _⟩ | ⟨hxr, _, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | htr | htr
  · exact .inr ⟨hx, .inl rfl⟩
  · rw [hx] at hxr; cases hxr
  · exact .inr ⟨hc.1, .inr (.inr hc)⟩
  · cases hw : b.isRoot w with
    | true => exact .inl ⟨rfl, .inl hc.2.symm⟩
    | false => exact .inr ⟨rfl, .inr (.inl hc.2.symm)⟩
  · exact .inl ⟨(b.toRoot_valid x _ htr).2.1, .inr htr⟩
  · have h := (b.toRoot_valid w _ htr).2.1; rw [hx] at h; cases h

private theorem retained_of_depth_lt {b : BlockedForest} {u v : b.Node}
    (h : b.depth u < b.depth v) : u ∈ b.retained v := by
  refine mem_retained.mpr ⟨fun heq => Nat.lt_irrefl _ (heq ▸ h), fun hanc => ?_⟩
  exact Nat.lt_asymm h hanc.depth_lt

private theorem retained_of_same_depth {b : BlockedForest} {u v : b.Node}
    (hne : u ≠ v) (h : b.depth u = b.depth v) : u ∈ b.retained v := by
  refine mem_retained.mpr ⟨hne, fun hanc => ?_⟩
  have hlt := hanc.depth_lt
  omega

private def orientNeighborMerge {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (x u v : s.forest.Node) (r : OrientedRole) (c : Concept)
    (hu : u ∈ s.forest.qualifiedNeighbors x r c)
    (hv : v ∈ s.forest.qualifiedNeighbors x r c)
    (hne : u ≠ v) (hnotRec : ¬ s.forest.RecordedDistinct u v) :
    { next : SROIQState rank p //
      (∀ i env, s.forest.Realizes i env → env u = env v → ∃ env', next.forest.Realizes i env') ∧
      SROIQStrictStep rank p s.forest next.forest } :=
  let b := s.forest
  have huSpec := mem_qualifiedNeighbors.mp hu
  have hvSpec := mem_qualifiedNeighbors.mp hv
  if hur : b.isRoot u = true then
    if hvr : b.isRoot v = true then
      let spec := orientRootMerge_spec hne s.geom.nomLevel0
      let pair := b.orientRootMerge u v
      let keep := pair.1
      let drop := pair.2
      have hcases : (keep = u ∧ drop = v) ∨ (keep = v ∧ drop = u) := spec.1
      have hkr : b.isRoot keep = true := hcases.elim (fun h => h.1 ▸ hur) (fun h => h.1 ▸ hvr)
      have hdr : b.isRoot drop = true := hcases.elim (fun h => h.2 ▸ hvr) (fun h => h.2 ▸ hur)
      have hk : keep ∈ b.retained drop := retained_of_isRoot hkr spec.2.1
      have hvalid : b.MergeValid keep drop := .inl ⟨hkr, fun _ => spec.2.2.2⟩
      let next := stateMerge s keep drop spec.2.2.1 hk hvalid
        (fun _ hf => by rw [hdr] at hf; cases hf)
      ⟨next,
        fun i env hreal heq => by
          have heq' : env keep = env drop :=
            hcases.elim (fun h => by rw [h.1, h.2]; exact heq) (fun h => by rw [h.1, h.2]; exact heq.symm)
          exact ⟨_, mergeForest_realizes hreal spec.2.2.1 hk hvalid heq'⟩,
        .rootMerge keep drop spec.2.2.1 hk hvalid hdr rfl⟩
    else
      have hvnr : b.isRoot v = false := Bool.eq_false_iff.mpr hvr
      have hv0 : v ≠ 0 := fun h => by rw [h, b.root0] at hvnr; cases hvnr
      have hk : u ∈ b.retained v := retained_of_isRoot hur hne
      have hvalid : b.MergeValid u v := .inl ⟨hur, fun h => by rw [hvnr] at h; cases h⟩
      have hbr : b.isRoot u = true → b.isRoot v = false →
          b.isRoot (b.parent v) = false → b.parent (b.parent v) ≠ u →
          b.depth (b.parent v) + b.nomLevel u ≤ sroiqMaxDepth rank p := by
        intro _ _ hpnr hpp
        cases hxr : b.isRoot x with
        | true =>
          rcases hvSpec.1 hxr with hvrt | hch
          · rw [hvrt] at hvnr; cases hvnr
          · rw [hch.2, hxr] at hpnr; cases hpnr
        | false =>
          rcases neighbor_of_blockable_cases hxr huSpec.2.1 with ⟨_, hup | hutr⟩ | ⟨huf, _⟩
          · rcases neighbor_of_blockable_cases hxr hvSpec.2.1 with ⟨hvrt, _⟩ | ⟨_, rfl | rfl | hch⟩
            · rw [hvrt] at hvnr; cases hvnr
            · rw [← hup, hur] at hpnr; cases hpnr
            · exact (hne hup).elim
            · exact (hpp (by rw [hch.2, hup])).elim
          · have htb : b.depth x + b.nomLevel u ≤ sroiqMaxDepth rank p := s.geom.toRootBound x (r, u) hutr
            rcases neighbor_of_blockable_cases hxr hvSpec.2.1 with ⟨hvrt, _⟩ | ⟨_, rfl | rfl | hch⟩
            · rw [hvrt] at hvnr; cases hvnr
            · have hlt := (Anc.parent (⟨hvnr, rfl⟩ : b.Child (b.parent v) v)).depth_lt
              omega
            · have h1 := (Anc.parent (⟨hvnr, rfl⟩ : b.Child (b.parent (b.parent x)) (b.parent x))).depth_lt
              have h2 := (Anc.parent (⟨hxr, rfl⟩ : b.Child (b.parent x) x)).depth_lt
              omega
            · rw [hch.2]; exact htb
          · rw [hur] at huf; cases huf
      let next := stateMerge s u v hv0 hk hvalid hbr
      ⟨next,
        fun i env hreal heq => ⟨_, mergeForest_realizes hreal hv0 hk hvalid heq⟩,
        .blockableMerge u v hv0 hk hvalid hvnr hnotRec rfl⟩
  else if hvr : b.isRoot v = true then
    have hunr : b.isRoot u = false := Bool.eq_false_iff.mpr hur
    have hu0 : u ≠ 0 := fun h => by rw [h, b.root0] at hunr; cases hunr
    have hk : v ∈ b.retained u := retained_of_isRoot hvr (Ne.symm hne)
    have hvalid : b.MergeValid v u := .inl ⟨hvr, fun h => by rw [hunr] at h; cases h⟩
    have hbr : b.isRoot v = true → b.isRoot u = false →
        b.isRoot (b.parent u) = false → b.parent (b.parent u) ≠ v →
        b.depth (b.parent u) + b.nomLevel v ≤ sroiqMaxDepth rank p := by
      intro _ _ hpnr hpp
      cases hxr : b.isRoot x with
      | true =>
        rcases huSpec.1 hxr with hurt | hch
        · rw [hurt] at hunr; cases hunr
        · rw [hch.2, hxr] at hpnr; cases hpnr
      | false =>
        rcases neighbor_of_blockable_cases hxr hvSpec.2.1 with ⟨_, hvp | hvtr⟩ | ⟨hvf, _⟩
        · rcases neighbor_of_blockable_cases hxr huSpec.2.1 with ⟨hurt, _⟩ | ⟨_, rfl | rfl | hch⟩
          · rw [hurt] at hunr; cases hunr
          · rw [← hvp, hvr] at hpnr; cases hpnr
          · exact (hne hvp.symm).elim
          · exact (hpp (by rw [hch.2, hvp])).elim
        · have htb : b.depth x + b.nomLevel v ≤ sroiqMaxDepth rank p := s.geom.toRootBound x (r, v) hvtr
          rcases neighbor_of_blockable_cases hxr huSpec.2.1 with ⟨hurt, _⟩ | ⟨_, rfl | rfl | hch⟩
          · rw [hurt] at hunr; cases hunr
          · have hlt := (Anc.parent (⟨hunr, rfl⟩ : b.Child (b.parent u) u)).depth_lt
            omega
          · have h1 := (Anc.parent (⟨hunr, rfl⟩ : b.Child (b.parent (b.parent x)) (b.parent x))).depth_lt
            have h2 := (Anc.parent (⟨hxr, rfl⟩ : b.Child (b.parent x) x)).depth_lt
            omega
          · rw [hch.2]; exact htb
        · rw [hvr] at hvf; cases hvf
    let next := stateMerge s v u hu0 hk hvalid hbr
    ⟨next,
      fun i env hreal heq => ⟨_, mergeForest_realizes hreal hu0 hk hvalid heq.symm⟩,
      .blockableMerge v u hu0 hk hvalid hunr (fun h => hnotRec h.symm) rfl⟩
  else
    have hunr : b.isRoot u = false := Bool.eq_false_iff.mpr hur
    have hvnr : b.isRoot v = false := Bool.eq_false_iff.mpr hvr
    have hu0 : u ≠ 0 := fun h => by rw [h, b.root0] at hunr; cases hunr
    have hv0 : v ≠ 0 := fun h => by rw [h, b.root0] at hvnr; cases hvnr
    if hpar : b.parent u = b.parent v then
      have hk : u ∈ b.retained v := retained_of_same_depth hne (by
        have h1 : b.Child (b.parent u) u := ⟨hunr, rfl⟩
        have h2 : b.Child (b.parent v) v := ⟨hvnr, rfl⟩
        rw [depth_child h1, depth_child h2, hpar])
      have hvalid : b.MergeValid u v := .inr ⟨hunr, hvnr, .inl hpar⟩
      let next := stateMerge s u v hv0 hk hvalid (fun hf => by rw [hunr] at hf; cases hf)
      ⟨next,
        fun i env hreal heq => ⟨_, mergeForest_realizes hreal hv0 hk hvalid heq⟩,
        .blockableMerge u v hv0 hk hvalid hvnr hnotRec rfl⟩
    else if hch1 : b.parent v = u then
      have hch : b.Child u v := ⟨hvnr, hch1⟩
      have hk : u ∈ b.retained v := retained_of_depth_lt (Anc.parent hch).depth_lt
      have hvalid : b.MergeValid u v := .inr ⟨hunr, hvnr, .inr (.inl hch)⟩
      let next := stateMerge s u v hv0 hk hvalid (fun hf => by rw [hunr] at hf; cases hf)
      ⟨next,
        fun i env hreal heq => ⟨_, mergeForest_realizes hreal hv0 hk hvalid heq⟩,
        .blockableMerge u v hv0 hk hvalid hvnr hnotRec rfl⟩
    else if hch2 : b.parent u = v then
      have hch : b.Child v u := ⟨hunr, hch2⟩
      have hk : v ∈ b.retained u := retained_of_depth_lt (Anc.parent hch).depth_lt
      have hvalid : b.MergeValid v u := .inr ⟨hvnr, hunr, .inr (.inl hch)⟩
      let next := stateMerge s v u hu0 hk hvalid (fun hf => by rw [hvnr] at hf; cases hf)
      ⟨next,
        fun i env hreal heq => ⟨_, mergeForest_realizes hreal hu0 hk hvalid heq.symm⟩,
        .blockableMerge v u hu0 hk hvalid hunr (fun h => hnotRec h.symm) rfl⟩
    else if hgp1 : b.isRoot (b.parent v) = false ∧ b.parent (b.parent v) = u then
      have hgp : b.Child u (b.parent v) := hgp1
      have hanc : b.Anc u v := .step (.parent hgp) ⟨hvnr, rfl⟩
      have hk : u ∈ b.retained v := retained_of_depth_lt hanc.depth_lt
      have hvalid : b.MergeValid u v := .inr ⟨hunr, hvnr, .inr (.inr hgp)⟩
      let next := stateMerge s u v hv0 hk hvalid (fun hf => by rw [hunr] at hf; cases hf)
      ⟨next,
        fun i env hreal heq => ⟨_, mergeForest_realizes hreal hv0 hk hvalid heq⟩,
        .blockableMerge u v hv0 hk hvalid hvnr hnotRec rfl⟩
    else
      have hgp2 : b.Child v (b.parent u) := by
        cases hxr : b.isRoot x with
        | true =>
          rcases huSpec.1 hxr with hu1 | hcu
          · rw [hu1] at hunr; cases hunr
          · rcases hvSpec.1 hxr with hv1 | hcv
            · rw [hv1] at hvnr; cases hvnr
            · exact (hpar (hcu.2.trans hcv.2.symm)).elim
        | false =>
          rcases neighbor_of_blockable_cases hxr huSpec.2.1 with ⟨hu1, _⟩ | ⟨_, rfl | rfl | hcu⟩
          · rw [hu1] at hunr; cases hunr
          · rcases neighbor_of_blockable_cases hxr hvSpec.2.1 with ⟨hv1, _⟩ | ⟨_, rfl | rfl | hcv⟩
            · rw [hv1] at hvnr; cases hvnr
            · exact (hne rfl).elim
            · exact (hch2 rfl).elim
            · exact (hch1 hcv.2).elim
          · rcases neighbor_of_blockable_cases hxr hvSpec.2.1 with ⟨hv1, _⟩ | ⟨_, rfl | rfl | hcv⟩
            · rw [hv1] at hvnr; cases hvnr
            · exact (hch1 rfl).elim
            · exact (hne rfl).elim
            · exact (hgp1 ⟨hcv.2.symm ▸ hxr, by rw [hcv.2]⟩).elim
          · rcases neighbor_of_blockable_cases hxr hvSpec.2.1 with ⟨hv1, _⟩ | ⟨_, rfl | rfl | hcv⟩
            · rw [hv1] at hvnr; cases hvnr
            · exact (hch2 hcu.2).elim
            · exact ⟨hcu.2.symm ▸ hxr, by rw [hcu.2]⟩
            · exact (hpar (hcu.2.trans hcv.2.symm)).elim
      have hanc : b.Anc v u := .step (.parent hgp2) ⟨hunr, rfl⟩
      have hk : v ∈ b.retained u := retained_of_depth_lt hanc.depth_lt
      have hvalid : b.MergeValid v u := .inr ⟨hvnr, hunr, .inr (.inr hgp2)⟩
      let next := stateMerge s v u hu0 hk hvalid (fun hf => by rw [hvnr] at hf; cases hf)
      ⟨next,
        fun i env hreal heq => ⟨_, mergeForest_realizes hreal hu0 hk hvalid heq.symm⟩,
        .blockableMerge v u hu0 hk hvalid hunr (fun h => hnotRec h.symm) rfl⟩

private def upperBoundBranches {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (x : s.forest.Node) (r : OrientedRole) (c : Concept) :
    (xs : List s.forest.Node) → (∀ w ∈ xs, w ∈ s.forest.qualifiedNeighbors x r c) →
    { bs : List (SROIQState rank p) //
      (∀ u ∈ xs, ∀ v ∈ xs, u.val < v.val → ¬ s.forest.RecordedDistinct u v →
        ∃ next ∈ bs, ∀ i env, s.forest.Realizes i env → env u = env v →
          ∃ env', next.forest.Realizes i env') ∧
      (∀ next ∈ bs, SROIQStrictStep rank p s.forest next.forest) }
  | [], _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | u :: xs, hsub =>
    have hu : u ∈ s.forest.qualifiedNeighbors x r c := hsub u (List.mem_cons_self ..)
    let tail := upperBoundBranches s x r c xs (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
    let rec pairWith : (ys : List s.forest.Node) →
        (∀ w ∈ ys, w ∈ s.forest.qualifiedNeighbors x r c) →
        { bs : List (SROIQState rank p) //
          (∀ v ∈ ys, u ≠ v → ¬ s.forest.RecordedDistinct u v →
            ∃ next ∈ bs, ∀ i env, s.forest.Realizes i env → env u = env v →
              ∃ env', next.forest.Realizes i env') ∧
          (∀ next ∈ bs, SROIQStrictStep rank p s.forest next.forest) }
      | [], _ => ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
      | v :: ys, hys =>
        let rest := pairWith ys (fun w hw => hys w (List.mem_cons_of_mem _ hw))
        if hcond : u ≠ v ∧ ¬ s.forest.recordedDistinctBool u v = true then
          let one := orientNeighborMerge s x u v r c hu (hys v (List.mem_cons_self ..))
            hcond.1 (fun h => hcond.2 (recordedDistinctBool_iff.mpr h))
          ⟨one.1 :: rest.1,
            fun w hw hne hnot => by
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact ⟨one.1, List.mem_cons_self .., one.2.1⟩
              · obtain ⟨b', hb', hmk⟩ := rest.2.1 w hw' hne hnot
                exact ⟨b', List.mem_cons_of_mem _ hb', hmk⟩,
            fun b' hb' => by
              rcases List.mem_cons.mp hb' with rfl | hb'
              · exact one.2.2
              · exact rest.2.2 b' hb'⟩
        else
          ⟨rest.1,
            fun w hw hne hnot => by
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact (hcond ⟨hne, fun h => hnot (recordedDistinctBool_iff.mp h)⟩).elim
              · exact rest.2.1 w hw' hne hnot,
            rest.2.2⟩
    let head := pairWith xs (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
    ⟨head.1 ++ tail.1,
      fun a ha b' hb' hlt hnot => by
        rcases List.mem_cons.mp ha with haeq | ha'
        · subst a
          rcases List.mem_cons.mp hb' with hbeq | hb''
          · subst b'; exact (Nat.lt_irrefl _ hlt).elim
          · obtain ⟨next, hmem, hmk⟩ := head.2.1 b' hb'' (fun h => Nat.lt_irrefl _ (h ▸ hlt)) hnot
            exact ⟨next, List.mem_append_left _ hmem, hmk⟩
        · rcases List.mem_cons.mp hb' with hbeq | hb''
          · subst b'
            obtain ⟨next, hmem, hmk⟩ := head.2.1 a ha' (fun h => Nat.lt_irrefl _ (h ▸ hlt)) (fun h => hnot h.symm)
            exact ⟨next, List.mem_append_left _ hmem, fun i env hreal heq => hmk i env hreal heq.symm⟩
          · obtain ⟨next, hmem, hmk⟩ := tail.2.1 a ha' b' hb'' hlt hnot
            exact ⟨next, List.mem_append_right _ hmem, hmk⟩,
      fun next hmem => (List.mem_append.mp hmem).elim (head.2.2 next) (tail.2.2 next)⟩

private theorem not_nodup_map_exists_pair {α β : Type} {xs : List α} {f : α → β}
    (hnd : xs.Nodup) (hnot : ¬ (xs.map f).Nodup) :
    ∃ u ∈ xs, ∃ v ∈ xs, u ≠ v ∧ f u = f v := by
  induction xs with
  | nil => exact (hnot List.nodup_nil).elim
  | cons a xs ih =>
    have ⟨ha, hxs⟩ := List.nodup_cons.mp hnd
    by_cases hmem : f a ∈ xs.map f
    · obtain ⟨v, hv, hfv⟩ := List.mem_map.mp hmem
      exact ⟨a, List.mem_cons_self .., v, List.mem_cons_of_mem _ hv,
        fun h => ha (h ▸ hv), hfv.symm⟩
    · have hnot' : ¬ (xs.map f).Nodup := fun h => hnot (List.nodup_cons.mpr ⟨hmem, h⟩)
      obtain ⟨u, hu, v, hv, hne, heq⟩ := ih hxs hnot'
      exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, hne, heq⟩

def inspectUpperBounds {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (unblocked : UnblockedIndex s.forest) :
    Inspection rank p s (∀ x, s.forest.reblock.Unblocked x →
      ∀ n r c, .max n r c ∈ s.forest.labels x →
      ¬ AtLeast (n + 1) (fun y =>
        (s.forest.isRoot x = true → s.forest.isRoot y = true ∨ s.forest.Child x y) ∧
        s.forest.Edge r x y ∧ c ∈ s.forest.labels y)) :=
  let b := s.forest
  inspectNodes fun x =>
    if hux : unblocked.val x then
      (inspectMatch (P := fun q =>
          ¬ AtLeast (q.1 + 1) (fun y =>
            (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge q.2.1 x y ∧ q.2.2 ∈ b.labels y))
        (b.labels x) (fun | .max n r c => some (n, r, c) | _ => none) fun d hd q hq =>
        have hd' : .max q.1 q.2.1 q.2.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
        let n := q.1
        let r := q.2.1
        let c := q.2.2
        let ys := b.qualifiedNeighbors x r c
        if hge : n + 1 ≤ ys.length then
          let res := upperBoundBranches s x r c ys (fun _ h => h)
          .step {
            branches := res.1
            sound := fun i _ env hreal => by
              have hmax : ¬ AtLeast (n + 1) (fun z => holdsOriented i r (env x) z ∧ holds i z c) :=
                hreal.labels x (.max n r c) hd'
              have hnotNd : ¬ (ys.map env).Nodup := by
                intro hnd
                apply hmax
                refine ⟨(ys.map env).take (n + 1), by simp [hge], hnd.sublist (List.take_sublist _ _), ?_⟩
                intro z hz
                have hz' := List.mem_of_mem_take hz
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz'
                have hySpec := mem_qualifiedNeighbors.mp hy
                exact ⟨hreal.edges r x y hySpec.2.1, hreal.labels y c hySpec.2.2⟩
              obtain ⟨u, hu, v, hv, hne, heq⟩ :=
                not_nodup_map_exists_pair (qualifiedNeighbors_nodup b x r c) hnotNd
              have hord : (u.val < v.val ∧ u ∈ ys ∧ v ∈ ys ∧ env u = env v) ∨
                          (v.val < u.val ∧ v ∈ ys ∧ u ∈ ys ∧ env v = env u) := by
                rcases Nat.lt_trichotomy u.val v.val with h1 | h2 | h3
                · exact .inl ⟨h1, hu, hv, heq⟩
                · exact (hne (Fin.ext h2)).elim
                · exact .inr ⟨h3, hv, hu, heq.symm⟩
              rcases hord with ⟨hlt, hu', hv', heq'⟩ | ⟨hlt, hv', hu', heq'⟩
              · have hnotRec : ¬ b.RecordedDistinct u v := fun hrec =>
                  hrec.elim (fun h => hreal.unequal u v h heq') (fun h => hreal.unequal v u h heq'.symm)
                obtain ⟨next, hmem, hmk⟩ := res.2.1 u hu' v hv' hlt hnotRec
                exact ⟨next, hmem, hmk i env hreal heq'⟩
              · have hnotRec : ¬ b.RecordedDistinct v u := fun hrec =>
                  hrec.elim (fun h => hreal.unequal v u h heq') (fun h => hreal.unequal u v h heq'.symm)
                obtain ⟨next, hmem, hmk⟩ := res.2.1 v hv' u hu' hlt hnotRec
                exact ⟨next, hmem, hmk i env hreal heq'⟩
            strict := res.2.2 }
        else
          .done fun ⟨ws, hlen, hnd, hsp⟩ => by
            have hsub : ws ⊆ ys := fun w hw => mem_qualifiedNeighbors.mpr (hsp w hw)
            have hle := hnd.length_le_of_subset hsub
            omega).mapDone fun h _ n r c hm => h (.max n r c) hm (n, r, c) rfl
    else
      .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim

/-! ### 8. Witness generation (`inspectWitnesses`) -/

def inspectWitnesses {rank : Rank} {p : Problem} (s : SROIQState rank p)
    (unblocked : UnblockedIndex s.forest) (skip : Nat → List Concept → OrientedRole → Concept → Bool) :
    Inspection rank p s (
      (∀ x, s.forest.reblock.Unblocked x → ∀ r c, .some r c ∈ s.forest.labels x → skip (s.forest.depth x) (s.forest.labels x) r c = true ∨
        ∃ y, (s.forest.isRoot x = true → s.forest.isRoot y = true ∨ s.forest.Child x y) ∧
          s.forest.Edge r x y ∧ c ∈ s.forest.labels y) ∧
      (∀ x, s.forest.reblock.Unblocked x → ∀ n r c, .min n r c ∈ s.forest.labels x →
        AtLeast n (fun y => (s.forest.isRoot x = true → s.forest.isRoot y = true ∨ s.forest.Child x y) ∧
          s.forest.Edge r x y ∧ c ∈ s.forest.labels y))) :=
  let b := s.forest
  let pSome : Inspection rank p s (∀ x, b.reblock.Unblocked x → ∀ r c, .some r c ∈ b.labels x →
      skip (b.depth x) (b.labels x) r c = true ∨
      ∃ y, (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge r x y ∧ c ∈ b.labels y) :=
    inspectNodes fun x =>
      if hux : unblocked.val x then
        (inspectMatch (P := fun q => skip (b.depth x) (b.labels x) q.1 q.2 = true ∨
            ∃ y, (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge q.1 x y ∧ q.2 ∈ b.labels y)
          (b.labels x) (fun | .some r c => some (r, c) | _ => none) fun d hd q hq =>
          have hd' : .some q.1 q.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
          let r := q.1
          let c := q.2
          let ys := b.qualifiedNeighbors x r c
          -- A skipped witness is left to an external cached model; the result is then
          -- only a candidate, and the caller must check the grafted model.
          if hsk : skip (b.depth x) (b.labels x) r c = true then .done (.inl hsk) else
          match hys : ys with
          | y :: _ =>
            .done (.inr ⟨y, mem_qualifiedNeighbors.mp (by change y ∈ ys; rw [hys]; exact List.mem_cons_self ..)⟩)
          | [] =>
            have hdx : b.depth x ≤ sroiqMaxDepth rank p :=
              unblocked_depth_le s.within (unblocked.isUnblocked.mp hux)
            have hsClos : .some r c ∈ sroiqClos p := s.within.labels x hd'
            have hrn : r.1 ∈ sroiqRoleNames p := (sroiqRoleNames_of_concept hsClos).1 r c rfl
            have hcClos : c ∈ sroiqClos p := sroiqClos_operands hsClos (by simp [operands])
            have hnotProt : ¬ b.GenProtected x (.some r c) := by
              rintro ⟨ws, hlen, _, _, hsp⟩
              cases ws with
              | nil => cases hlen
              | cons w _ =>
                have hm : w ∈ ys := mem_qualifiedNeighbors.mpr (hsp w (List.mem_cons_self ..))
                rw [hys] at hm; cases hm
            let next := stateAppendChildren s 1 x r c hrn hcClos hdx
            .step {
              branches := [next]
              sound := fun i _ env hreal => by
                obtain ⟨w, hw1, hw2⟩ := hreal.labels x (.some r c) hd'
                refine ⟨next, List.mem_cons_self .., ?_⟩
                exact appendChildren_realizes hreal ⟨[w], rfl,
                  List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
                  fun z hz => by obtain rfl := List.mem_singleton.mp hz; exact ⟨hw1, hw2⟩⟩
              strict := fun b' hb' => by
                obtain rfl := List.mem_singleton.mp hb'
                exact .generate 1 x r c hdx hrn hcClos (.inl ⟨hsClos, rfl, hnotProt⟩) rfl }).mapDone
          fun h _ r c hm => h (.some r c) hm (r, c) rfl
      else
        .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim
  let pMin : Inspection rank p s (∀ x, b.reblock.Unblocked x → ∀ n r c, .min n r c ∈ b.labels x →
      AtLeast n (fun y => (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge r x y ∧ c ∈ b.labels y)) :=
    inspectNodes fun x =>
      if hux : unblocked.val x then
        (inspectMatch (P := fun q =>
            AtLeast q.1 (fun y => (b.isRoot x = true → b.isRoot y = true ∨ b.Child x y) ∧ b.Edge q.2.1 x y ∧ q.2.2 ∈ b.labels y))
          (b.labels x) (fun | .min n r c => some (n, r, c) | _ => none) fun d hd q hq =>
          have hd' : .min q.1 q.2.1 q.2.2 ∈ b.labels x := by cases d <;> cases hq; exact hd
          let n := q.1
          let r := q.2.1
          let c := q.2.2
          let ys := b.qualifiedNeighbors x r c
          if hge : n ≤ ys.length then
            .done ⟨ys.take n, by simp [n, hge],
              (qualifiedNeighbors_nodup b x r c).sublist (List.take_sublist _ _),
              fun y hy => mem_qualifiedNeighbors.mp (List.mem_of_mem_take hy)⟩
          else
            have hdx : b.depth x ≤ sroiqMaxDepth rank p :=
              unblocked_depth_le s.within (unblocked.isUnblocked.mp hux)
            have hmClos : .min n r c ∈ sroiqClos p := s.within.labels x hd'
            have hrn : r.1 ∈ sroiqRoleNames p := (sroiqRoleNames_of_concept hmClos).2.2.1 n r c rfl
            have hcClos : c ∈ sroiqClos p := sroiqClos_operands hmClos (by simp [operands])
            have hnotProt : ¬ b.GenProtected x (.min n r c) := by
              rintro ⟨ws, hlen, hnd, _, hsp⟩
              have hsub : ws ⊆ ys := fun w hw => mem_qualifiedNeighbors.mpr (hsp w hw)
              have hle := hnd.length_le_of_subset hsub
              omega
            let next := stateAppendChildren s n x r c hrn hcClos hdx
            .step {
              branches := [next]
              sound := fun i _ env hreal =>
                ⟨next, List.mem_cons_self .., appendChildren_realizes hreal (hreal.labels x (.min n r c) hd')⟩
              strict := fun b' hb' => by
                obtain rfl := List.mem_singleton.mp hb'
                exact .generate n x r c hdx hrn hcClos (.inr ⟨hmClos, hnotProt⟩) rfl }).mapDone
          fun h _ n r c hm => h (.min n r c) hm (n, r, c) rfl
      else
        .done fun hu => (hux (unblocked.isUnblocked.mpr hu)).elim
  pSome.andThen fun _ => pMin

end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
