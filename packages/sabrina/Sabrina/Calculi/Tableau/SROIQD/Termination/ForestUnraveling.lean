import Sabrina.Calculi.Tableau.SROIQD.Termination.BlockedForest
import Proofs.Calculi.Tableau.SROIQD.Termination.BlockedForest

/-!
Infinite forest-unraveling model construction and dual Truth Lemma for full
cyclic `SROIQ` (including nominals, ABoxes, regular role chains, inverse roles,
qualified number restrictions, and object `HasKey` axioms).
-/

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse holdsRole)
open Sabrina.OWL2.Datatypes (Value datatypeMap decodeLiteral)
open Sabrina.RoleChains (Rank PathRegex)
open Sabrina.RoleChains.SimpleRoles (Simple)
open Sabrina.RoleChains.TransitivePaths (WordPath converse_converse)
open Sabrina.RoleChains.RankedPaths (Generated complete normalize)

namespace BlockedForest

variable {b : BlockedForest}

/-! ### Unraveled forest paths -/

def walkTail (b : BlockedForest) (start : b.Node) : List b.Node → b.Node
  | [] => start
  | c :: _ => b.target c

inductive Walk (b : BlockedForest) (start : b.Node) : List b.Node → Prop where
  | root : b.isRoot start = true → Walk b start []
  | step {xs c} : Walk b start xs → b.Child (b.walkTail start xs) c → Walk b start (c :: xs)

structure Path (b : BlockedForest) where
  start : b.Node
  steps : List b.Node
  valid : b.Walk start steps

namespace Path

def root (b : BlockedForest) (r : b.Node) (hr : b.isRoot r = true) : b.Path :=
  ⟨r, [], .root hr⟩

def root0 (b : BlockedForest) : b.Path :=
  root b 0 b.root0

def tailNode (x : b.Path) : b.Node := b.walkTail x.start x.steps

def extend (x : b.Path) (c : b.Node) (hc : b.Child x.tailNode c) : b.Path :=
  ⟨x.start, c :: x.steps, .step x.valid hc⟩

/-- Canonical path ending at any unblocked node `x`. -/
def canonical (b : BlockedForest) (hw : b.BlockingValid) (x : b.Node)
    (hu : b.Unblocked x) : {p : b.Path // p.tailNode = x} :=
  if hr : b.isRoot x = true then
    ⟨Path.root b x hr, rfl⟩
  else
    have hnr : b.isRoot x = false := Bool.eq_false_iff.mpr hr
    have hch : b.Child (b.parent x) x := ⟨hnr, rfl⟩
    have hpu : b.Unblocked (b.parent x) := unblocked_ancestor hu (.parent hch)
    let p := canonical b hw (b.parent x) hpu
    ⟨p.val.extend x (p.property.symm ▸ hch), by
      change b.target x = x
      exact target_of_unblocked hu⟩
termination_by x.val
decreasing_by exact b.parent_lt x (Bool.eq_false_iff.mpr hr)

end Path

/-! ### Base graph of the forest unraveling -/

def Base (b : BlockedForest) (r : OrientedRole) (x y : b.Path) : Prop :=
  (y = x ∧ r.1 ∈ b.loops x.tailNode) ∨
  (x.steps = [] ∧ y.steps = [] ∧ b.RootEdge r x.start y.start) ∨
  (∃ c, y.start = x.start ∧ y.steps = c :: x.steps ∧ b.Down r c) ∨
  (∃ c, x.start = y.start ∧ x.steps = c :: y.steps ∧ b.Down (converse r) c) ∨
  (x.steps ≠ [] ∧ y.steps = [] ∧ (r, y.start) ∈ b.toRoot x.tailNode) ∨
  (x.steps = [] ∧ y.steps ≠ [] ∧ (converse r, x.start) ∈ b.toRoot y.tailNode)

/-! ### Unraveled OWL 2 Direct Semantics interpretation -/

def baseInterpretation (b : BlockedForest) : Sabrina.ALC.Interpretation where
  Domain := b.Path
  nonempty := ⟨Path.root0 b⟩
  atom a x := .lit a true ∈ b.labels x.tailNode
  role r x y := b.Base (r, false) x y

noncomputable def fallbackNamedPath (b : BlockedForest) : b.Path :=
  match h : b.noms with
  | [] => Path.root0 b
  | (_, r) :: _ => Path.root b r (b.noms_valid _ (h ▸ List.mem_cons_self ..))

noncomputable def evalIndividual (b : BlockedForest) (ind : Individual) : b.Path := by
  classical
  exact if h : ∃ r, b.BoundTo ind r then
    Path.root b (Classical.choose h) (Classical.choose_spec h).isRoot
  else
    fallbackNamedPath b

def namedPath (b : BlockedForest) (x : b.Path) : Prop :=
  if b.noms.isEmpty then x = Path.root0 b
  else x.steps = [] ∧ b.isNamedRoot x.start = true

theorem namedPath_individual (b : BlockedForest) (a : IRI) :
    namedPath b (evalIndividual b (.named a)) := by
  classical
  by_cases hex : ∃ r, b.BoundTo (.named a) r
  · have heval : evalIndividual b (.named a) =
        Path.root b (Classical.choose hex) (Classical.choose_spec hex).isRoot := by
      unfold evalIndividual; rw [dite_eq_left hex]
    rw [heval]
    have hspec : (a, Classical.choose hex) ∈ b.noms := Classical.choose_spec hex
    unfold namedPath
    cases hn : b.noms with
    | nil => rw [hn] at hspec; cases hspec
    | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Path.root, true_and]
      unfold isNamedRoot
      exact List.any_eq_true.mpr ⟨(a, Classical.choose hex), hspec, beq_self_eq_true _⟩
  · have heval : evalIndividual b (.named a) = fallbackNamedPath b := by
      unfold evalIndividual; rw [dite_eq_right hex]
    rw [heval]
    unfold namedPath
    cases hn : b.noms with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      unfold fallbackNamedPath
      split
      · rfl
      · rename_i heq; rw [hn] at heq; cases heq
    | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hfb : fallbackNamedPath b = Path.root b hd.2 (b.noms_valid hd (hn ▸ List.mem_cons_self ..)) := by
        unfold fallbackNamedPath
        split
        · rename_i heq; rw [hn] at heq; cases heq
        · rename_i a₀ r₀ tl' heq
          rw [hn] at heq
          cases heq
          rfl
      rw [hfb]
      refine ⟨rfl, ?_⟩
      unfold isNamedRoot
      exact List.any_eq_true.mpr ⟨hd, hn ▸ List.mem_cons_self .., beq_self_eq_true _⟩

def pathSubjLabels (b : BlockedForest) (x : b.Path) : List (Nat × List Concept) :=
  if x.steps.isEmpty then b.rootSubjects else [(x.tailNode.val, b.labels x.tailNode)]

def pathKeyDisjoint (b : BlockedForest) (x : b.Path) : List (Nat × Nat × IRI) :=
  if x.steps.isEmpty then b.keyDisjoint.map (fun (r₁, r₂, dp) => (r₁.val, r₂.val, dp)) else []

def pathCSP (b : BlockedForest) (p : Problem) (x : b.Path) : DataCSP :=
  mkSubjectsDataCSP p (b.pathSubjLabels x) (b.pathKeyDisjoint x)

def pathSol (b : BlockedForest) (p : Problem) (x : b.Path) : List DataEdge :=
  (solveDataCSP (b.pathCSP p x)).getD []

noncomputable abbrev toUnraveledInterpretation (b : BlockedForest) (p : Problem) :
    Interpretation datatypeMap where
  Object := b.Path
  objectNonempty := ⟨Path.root0 b⟩
  Data := Option Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := Option.some.inj
  classes a x :=
    if a = thing then True
    else if a = nothing then False
    else .lit a true ∈ b.labels x.tailNode
  objectProperties r x y :=
    if r = topObjectProperty then True
    else if r = bottomObjectProperty then False
    else (complete b.baseInterpretation p.rules p.chains).role r x y
  dataProperties r x y :=
    if r = topDataProperty then True
    else if r = bottomDataProperty then False
    else ∃ v : Value, y = some v ∧ (r, x.tailNode.val, v) ∈ b.pathSol p x
  individuals := evalIndividual b
  datatypes t y := t = literalDatatype ∨ ∃ v, datatypeMap.valueSpace t v ∧ some v = y
  literalValue := decodeLiteral
  lexicalAgreement := fun _ _ h => h
  named := namedPath b
  namedIndividual := namedPath_individual b
  thingExt := by simp
  nothingExt := by
    have h : nothing ≠ thing := by decide
    intro x; simp [h]
  topObjectExt := by simp
  bottomObjectExt := by
    have h : bottomObjectProperty ≠ topObjectProperty := by decide
    intro x y; simp [h]
  topDataExt := by simp
  bottomDataExt := by
    have h : bottomDataProperty ≠ topDataProperty := by decide
    intro x y; simp [h]
  literalDatatypeExt := by simp
  datatypeAgreement := by
    intro t ht y
    have hn : t ≠ literalDatatype := fun e => datatypeMap.literal_not_builtin (e ▸ ht)
    simp [hn]
    exact Iff.rfl

end BlockedForest

end Sabrina.OWL2.SROIQD.Termination
