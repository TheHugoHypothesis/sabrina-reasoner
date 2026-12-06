import Sabrina.Calculi.Tableau.SROIQD.Termination.SROIQOps.LocalOps

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.RoleChains.TransitivePaths (converse_converse)

namespace BlockedForest

/-! ### Blockable witness generation (`appendChildren`) -/

def oldNode {b : BlockedForest} (n : Nat) (x : b.Node) : Fin (b.size + n + 1) :=
  ⟨x.val, by omega⟩

def newNode (b : BlockedForest) {n : Nat} (k : Fin n) : Fin (b.size + n + 1) :=
  ⟨b.size + 1 + k.val, by omega⟩

private def onExtended {b : BlockedForest} {n : Nat} {α : Type}
    (old : b.Node → α) (fresh : Fin n → α) (x : Fin (b.size + n + 1)) : α :=
  if h : x.val < b.size + 1 then old ⟨x.val, h⟩
  else fresh ⟨x.val - (b.size + 1), by have hx := x.isLt; omega⟩

theorem onExtended_old {b : BlockedForest} {n : Nat} {α : Type}
    {old : b.Node → α} {fresh : Fin n → α} (x : b.Node) :
    onExtended old fresh (oldNode n x) = old x := by
  simp [onExtended, oldNode, x.isLt]

theorem onExtended_new {b : BlockedForest} {n : Nat} {α : Type}
    {old : b.Node → α} {fresh : Fin n → α} (k : Fin n) :
    onExtended old fresh (b.newNode k) = fresh k := by
  have h : ¬ (b.size + 1 + k.val < b.size + 1) := by omega
  simp [onExtended, newNode, h]

theorem oldNode_inj {b : BlockedForest} {n : Nat} {x y : b.Node}
    (h : oldNode n x = oldNode n y) : x = y :=
  Fin.ext (by simpa [oldNode] using congrArg Fin.val h)

theorem newNode_inj {b : BlockedForest} {n : Nat} {j k : Fin n}
    (h : b.newNode j = b.newNode k) : j = k :=
  Fin.ext (by have := congrArg Fin.val h; dsimp [newNode] at this; omega)

theorem old_ne_new {b : BlockedForest} {n : Nat} (x : b.Node) (k : Fin n) :
    oldNode n x ≠ b.newNode k := by
  intro h; have := congrArg Fin.val h; dsimp [oldNode, newNode] at this; omega

theorem extended_cases {b : BlockedForest} {n : Nat} (x : Fin (b.size + n + 1)) :
    (∃ z : b.Node, x = oldNode n z) ∨ (∃ k : Fin n, x = b.newNode k) := by
  by_cases h : x.val < b.size + 1
  · exact .inl ⟨⟨x.val, h⟩, Fin.ext rfl⟩
  · exact .inr ⟨⟨x.val - (b.size + 1), by omega⟩, Fin.ext (by dsimp [newNode]; omega)⟩

private def freshPairs (b : BlockedForest) (n : Nat) :
    List (Fin (b.size + n + 1) × Fin (b.size + n + 1)) :=
  (List.finRange n).flatMap fun j =>
    (List.finRange n).filterMap fun k =>
      if j.val < k.val then some (b.newNode j, b.newNode k) else none

/-- Append `n` fresh blockable children of `x`, linked by `r` with label `c`
and pairwise recorded unequal. -/
def appendChildren (b : BlockedForest) (n : Nat) (x : b.Node) (r : OrientedRole)
    (c : Concept) : BlockedForest where
  size := b.size + n
  isRoot := onExtended b.isRoot (fun _ => false)
  root0 := by simpa [oldNode, onExtended] using b.root0
  nomLevel := onExtended b.nomLevel (fun _ => 0)
  parent := onExtended (fun u => oldNode n (b.parent u)) (fun _ => oldNode n x)
  parent_lt := by
    intro y hy
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · rw [onExtended_old] at hy ⊢
      exact b.parent_lt z hy
    · rw [onExtended_new]
      dsimp [oldNode, newNode]; omega
  labels := onExtended b.labels (fun _ => [c])
  guardLabels := onExtended b.guardLabels (fun _ => [])
  down := onExtended b.down (fun _ => if r.2 then [] else [r.1])
  up := onExtended b.up (fun _ => if r.2 then [r.1] else [])
  loops := onExtended b.loops (fun _ => [])
  rootEdges := b.rootEdges.map fun (s, u, v) => (s, oldNode n u, oldNode n v)
  rootEdges_valid := by
    intro e he
    obtain ⟨⟨s, u, v⟩, hm, rfl⟩ := List.mem_map.mp he
    have ⟨hu, hv, hne⟩ := b.rootEdges_valid _ hm
    exact ⟨by rw [onExtended_old]; exact hu, by rw [onExtended_old]; exact hv,
      fun h => hne (oldNode_inj h)⟩
  toRoot := onExtended (fun u => (b.toRoot u).map fun (s, t) => (s, oldNode n t)) (fun _ => [])
  toRoot_valid := by
    intro y e he
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · rw [onExtended_old] at he
      obtain ⟨⟨s, t⟩, hm, rfl⟩ := List.mem_map.mp he
      have ⟨hz, ht, hnp⟩ := b.toRoot_valid z _ hm
      exact ⟨by rw [onExtended_old]; exact hz, by rw [onExtended_old]; exact ht,
        by rw [onExtended_old]; exact fun h => hnp (oldNode_inj h)⟩
    · rw [onExtended_new] at he; cases he
  noms := b.noms.map fun (a, u) => (a, oldNode n u)
  noms_valid := by
    intro q hq
    obtain ⟨⟨a, u⟩, hm, rfl⟩ := List.mem_map.mp hq
    rw [onExtended_old]; exact b.noms_valid _ hm
  anons := b.anons.map fun (k, u) => (k, oldNode n u)
  anons_valid := by
    intro q hq
    obtain ⟨⟨k, u⟩, hm, rfl⟩ := List.mem_map.mp hq
    rw [onExtended_old]; exact b.anons_valid _ hm
  unequal := b.unequal.map (fun (u, v) => (oldNode n u, oldNode n v)) ++ freshPairs b n
  nnBounds := b.nnBounds.map fun (u, s, d, ts) => (oldNode n u, s, d, ts.map (oldNode n))
  nnBounds_valid := by
    intro e he
    obtain ⟨⟨u, s, d, ts⟩, hm, rfl⟩ := List.mem_map.mp he
    have ⟨hu, hts⟩ := b.nnBounds_valid _ hm
    refine ⟨by rw [onExtended_old]; exact hu, fun o ho => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
    simpa only [onExtended_old] using hts t ht
  blockedBy _ := none
  keyDisjoint := b.keyDisjoint.map fun (r₁, r₂, dp) => (oldNode n r₁, oldNode n r₂, dp)
  keyDisjoint_valid := by
    intro e he
    obtain ⟨⟨r₁, r₂, dp⟩, hm, rfl⟩ := List.mem_map.mp he
    have ⟨hr₁, hr₂⟩ := b.keyDisjoint_valid _ hm
    exact ⟨by rw [onExtended_old]; exact hr₁, by rw [onExtended_old]; exact hr₂⟩

theorem appendChildren_child_old {b : BlockedForest} {n : Nat} {x u v : b.Node}
    {r : OrientedRole} {c : Concept} :
    (b.appendChildren n x r c).Child (oldNode n u) (oldNode n v) ↔ b.Child u v := by
  simp only [Child, appendChildren, onExtended_old]
  exact and_congr Iff.rfl ⟨oldNode_inj, congrArg (oldNode n)⟩

theorem appendChildren_child_new {b : BlockedForest} {n : Nat} {x u : b.Node} {k : Fin n}
    {r : OrientedRole} {c : Concept} :
    (b.appendChildren n x r c).Child (oldNode n u) (b.newNode k) ↔ u = x := by
  simp only [Child, appendChildren, onExtended_new, true_and]
  exact ⟨fun h => (oldNode_inj h).symm, fun h => h ▸ rfl⟩

theorem nodup_getElem_inj {α : Type} {l : List α} (h : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  have hp := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · exact (hp i j hi hj hlt heq).elim
  · rfl
  · exact (hp j i hj hi hgt heq.symm).elim

theorem pairwise_lt_finRange (n : Nat) :
    (List.finRange n).Pairwise (fun j k : Fin n => j.val < k.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hlt
  simp [hlt]

theorem appendChildren_depth_old {b : BlockedForest} {n : Nat} {x : b.Node}
    {r : OrientedRole} {c : Concept} (z : b.Node) :
    (b.appendChildren n x r c).depth (oldNode n z) = b.depth z := by
  by_cases hr : b.isRoot z = true
  · have hr' : (b.appendChildren n x r c).isRoot (oldNode n z) = true := by
      simpa [appendChildren, onExtended_old] using hr
    rw [depth_root hr', depth_root hr]
  · have hnr : b.isRoot z = false := Bool.eq_false_iff.mpr hr
    have hc : b.Child (b.parent z) z := ⟨hnr, rfl⟩
    have hc' : (b.appendChildren n x r c).Child (oldNode n (b.parent z)) (oldNode n z) :=
      appendChildren_child_old.mpr hc
    rw [depth_child hc, depth_child hc', appendChildren_depth_old (b.parent z)]
termination_by z.val
decreasing_by exact b.parent_lt z (Bool.eq_false_iff.mpr hr)

theorem appendChildren_depth_new {b : BlockedForest} {n : Nat} {x : b.Node}
    {r : OrientedRole} {c : Concept} (k : Fin n) :
    (b.appendChildren n x r c).depth (b.newNode k) = b.depth x + 1 := by
  have hc : (b.appendChildren n x r c).Child (oldNode n x) (b.newNode k) :=
    appendChildren_child_new.mpr rfl
  rw [depth_child hc, appendChildren_depth_old x]

theorem appendChildren_edge_old {b : BlockedForest} {n : Nat} {x u v : b.Node}
    {r s : OrientedRole} {c : Concept} (he : b.Edge s u v) :
    (b.appendChildren n x r c).Edge s (oldNode n u) (oldNode n v) := by
  rcases he with ⟨rfl, h⟩ | ⟨hu, hv, h⟩ | ⟨hc, h⟩ | ⟨hc, h⟩ | h | h
  · exact .inl ⟨rfl, by simpa [appendChildren, onExtended_old] using h⟩
  · refine .inr (.inl ⟨by simpa [appendChildren, onExtended_old] using hu,
      by simpa [appendChildren, onExtended_old] using hv, ?_⟩)
    rcases s with ⟨s, _ | _⟩ <;> exact List.mem_map.mpr ⟨_, h, rfl⟩
  · refine .inr (.inr (.inl ⟨appendChildren_child_old.mpr hc, ?_⟩))
    rcases s with ⟨s, _ | _⟩ <;> simpa [Down, appendChildren, onExtended_old] using h
  · refine .inr (.inr (.inr (.inl ⟨appendChildren_child_old.mpr hc, ?_⟩)))
    rcases s with ⟨s, _ | _⟩ <;> simpa [Down, converse, appendChildren, onExtended_old] using h
  · refine .inr (.inr (.inr (.inr (.inl ?_))))
    simp only [appendChildren, onExtended_old]
    exact List.mem_map.mpr ⟨(s, v), h, rfl⟩
  · refine .inr (.inr (.inr (.inr (.inr ?_))))
    simp only [appendChildren, onExtended_old]
    exact List.mem_map.mpr ⟨(converse s, u), h, rfl⟩

theorem appendChildren_edge_new {b : BlockedForest} {n : Nat} {x : b.Node} {k : Fin n}
    {r : OrientedRole} {c : Concept} :
    (b.appendChildren n x r c).Edge r (oldNode n x) (b.newNode k) := by
  apply (edge_child_iff (appendChildren_child_new.mpr rfl)).mpr
  rcases r with ⟨r, _ | _⟩ <;> simp [Down, appendChildren, onExtended_new]

theorem appendChildren_protected_new (b : BlockedForest) (n : Nat) (x : b.Node)
    (r : OrientedRole) (c : Concept) :
    (b.appendChildren n x r c).ProtectedWitnesses (oldNode n x) r c n := by
  refine ⟨(List.finRange n).map b.newNode, ?_, ?_, ?_, ?_⟩
  · exact (List.length_map _).trans (List.length_finRange)
  · exact List.pairwise_map.mpr
      ((List.nodup_finRange n).imp fun hne heq => hne (newNode_inj heq))
  · refine List.pairwise_map.mpr ((pairwise_lt_finRange n).imp fun {j k} hlt => ?_)
    refine .inl (List.mem_append_right _ ?_)
    unfold freshPairs
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      List.mem_filterMap.mpr ⟨k, List.mem_finRange k, by simp [hlt]; rfl⟩⟩
  · intro y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    refine ⟨fun _ => .inr (appendChildren_child_new.mpr rfl), appendChildren_edge_new, ?_⟩
    simp [appendChildren, onExtended_new]

theorem appendChildren_protected_old {b : BlockedForest} {n : Nat} {x z : b.Node}
    {r s : OrientedRole} {c d : Concept} {m : Nat}
    (hp : b.ProtectedWitnesses z s d m) :
    (b.appendChildren n x r c).ProtectedWitnesses (oldNode n z) s d m := by
  obtain ⟨ys, hlen, hnd, hdist, hspec⟩ := hp
  refine ⟨ys.map (oldNode n), ?_, ?_, ?_, ?_⟩
  · exact (List.length_map _).trans hlen
  · exact List.pairwise_map.mpr (hnd.imp fun hne heq => hne (oldNode_inj heq))
  · refine List.pairwise_map.mpr (hdist.imp fun hd => ?_)
    rcases hd with h | h
    · exact .inl (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))
    · exact .inr (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    have ⟨hroot, hedge, hlab⟩ := hspec w hw
    refine ⟨fun hr => ?_, appendChildren_edge_old hedge, by simpa [appendChildren, onExtended_old] using hlab⟩
    simp only [appendChildren, onExtended_old] at hr
    rcases hroot hr with hrw | hcw
    · exact .inl (by simpa [appendChildren, onExtended_old] using hrw)
    · exact .inr (appendChildren_child_old.mpr hcw)

theorem appendChildren_realizes {b : BlockedForest} {i : Interpretation datatypeMap}
    {env : b.Node → i.Object} (hr : b.Realizes i env) {n : Nat} {x : b.Node}
    {r : OrientedRole} {c : Concept}
    (hw : AtLeast n (fun w => holdsOriented i r (env x) w ∧ holds i w c)) :
    ∃ env', (b.appendChildren n x r c).Realizes i env' := by
  obtain ⟨ws, hlen, hnd, hspec⟩ := hw
  let fresh (k : Fin n) : i.Object := ws[k.val]'(hlen ▸ k.isLt)
  let env' := onExtended env fresh
  refine ⟨env', ?_⟩
  constructor
  case labels =>
    intro y d hd
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simp only [appendChildren, env', onExtended_old] at hd ⊢; exact hr.labels z d hd
    · simp only [appendChildren, env', onExtended_new] at hd ⊢
      obtain rfl := List.mem_singleton.mp hd
      exact (hspec _ (List.getElem_mem _)).2
  case edges =>
    intro s u v huv
    rcases huv with ⟨rfl, hl⟩ | ⟨hu, hv, hre⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | htr | htr
    · rcases extended_cases (b := b) u with ⟨z, rfl⟩ | ⟨k, rfl⟩
      · simp only [appendChildren, env', onExtended_old] at hl ⊢; exact hr.edges s z z (.inl ⟨rfl, hl⟩)
      · simp only [appendChildren, onExtended_new] at hl; cases hl
    · rcases extended_cases (b := b) u with ⟨zu, rfl⟩ | ⟨k, rfl⟩
      · rcases extended_cases (b := b) v with ⟨zv, rfl⟩ | ⟨k', rfl⟩
        · simp only [env', onExtended_old]
          rcases s with ⟨sn, _ | _⟩
          · obtain ⟨⟨s', a, d⟩, hm, heq⟩ := List.mem_map.mp hre
            obtain ⟨h1, ha, hd⟩ : s' = sn ∧ oldNode n a = oldNode n zu ∧ oldNode n d = oldNode n zv :=
              ⟨congrArg Prod.fst heq, congrArg (fun q => q.2.1) heq, congrArg (fun q => q.2.2) heq⟩
            rw [← h1, ← oldNode_inj ha, ← oldNode_inj hd]
            exact hr.edges (s', false) a d (.inr (.inl ⟨(b.rootEdges_valid _ hm).1, (b.rootEdges_valid _ hm).2.1, hm⟩))
          · obtain ⟨⟨s', a, d⟩, hm, heq⟩ := List.mem_map.mp hre
            obtain ⟨h1, ha, hd⟩ : s' = sn ∧ oldNode n a = oldNode n zv ∧ oldNode n d = oldNode n zu :=
              ⟨congrArg Prod.fst heq, congrArg (fun q => q.2.1) heq, congrArg (fun q => q.2.2) heq⟩
            rw [← h1, ← oldNode_inj ha, ← oldNode_inj hd]
            exact hr.edges (s', true) d a (.inr (.inl ⟨(b.rootEdges_valid _ hm).2.1, (b.rootEdges_valid _ hm).1, hm⟩))
        · simp only [appendChildren, onExtended_new] at hv; cases hv
      · simp only [appendChildren, onExtended_new] at hu; cases hu
    · rcases extended_cases (b := b) u with ⟨zu, rfl⟩ | ⟨k, rfl⟩
      · rcases extended_cases (b := b) v with ⟨zv, rfl⟩ | ⟨k', rfl⟩
        · simp only [env', onExtended_old]
          have hco := appendChildren_child_old.mp hc
          have hdo : b.Down s zv := by rcases s with ⟨s, _ | _⟩ <;> simpa [Down, appendChildren, onExtended_old] using hd
          exact hr.edges s zu zv (.inr (.inr (.inl ⟨hco, hdo⟩)))
        · obtain rfl := appendChildren_child_new.mp hc
          simp only [env', onExtended_old, onExtended_new]
          have hsr : s = r := by
            rcases s with ⟨sn, _ | _⟩ <;> rcases r with ⟨rn, _ | _⟩ <;>
              simp [Down, appendChildren, onExtended_new] at hd <;> subst hd <;> rfl
          subst hsr
          exact (hspec _ (List.getElem_mem _)).1
      · rcases extended_cases (b := b) v with ⟨zv, rfl⟩ | ⟨k', rfl⟩
        · have := hc.2; simp only [appendChildren, onExtended_old] at this
          exact (old_ne_new _ _ this).elim
        · have := hc.2; simp only [appendChildren, onExtended_new] at this
          exact (old_ne_new _ _ this).elim
    · rcases extended_cases (b := b) u with ⟨zu, rfl⟩ | ⟨k, rfl⟩
      · rcases extended_cases (b := b) v with ⟨zv, rfl⟩ | ⟨k', rfl⟩
        · simp only [env', onExtended_old]
          have hco := appendChildren_child_old.mp hc
          have hdo : b.Down (converse s) zu := by
            rcases s with ⟨s, _ | _⟩ <;> simpa [Down, converse, appendChildren, onExtended_old] using hd
          exact hr.edges s zu zv (.inr (.inr (.inr (.inl ⟨hco, hdo⟩))))
        · have := hc.2; simp only [appendChildren, onExtended_old] at this
          exact (old_ne_new _ _ this).elim
      · rcases extended_cases (b := b) v with ⟨zv, rfl⟩ | ⟨k', rfl⟩
        · obtain rfl := appendChildren_child_new.mp hc
          simp only [env', onExtended_old, onExtended_new]
          have hsr : converse s = r := by
            rcases s with ⟨sn, _ | _⟩ <;> rcases r with ⟨rn, _ | _⟩ <;>
              simp [Down, converse, appendChildren, onExtended_new] at hd <;> subst hd <;> rfl
          rw [← converse_converse s, hsr]
          exact (orientation_flip i r _ _).mpr (hspec _ (List.getElem_mem _)).1
        · have := hc.2; simp only [appendChildren, onExtended_new] at this
          exact (old_ne_new _ _ this).elim
    · rcases extended_cases (b := b) u with ⟨zu, rfl⟩ | ⟨k, rfl⟩
      · simp only [appendChildren, onExtended_old] at htr
        obtain ⟨⟨s', t⟩, hm, heq⟩ := List.mem_map.mp htr
        cases heq
        simp only [env', onExtended_old]
        exact hr.edges s' zu t (.inr (.inr (.inr (.inr (.inl hm)))))
      · simp only [appendChildren, onExtended_new] at htr; cases htr
    · rcases extended_cases (b := b) v with ⟨zv, rfl⟩ | ⟨k, rfl⟩
      · simp only [appendChildren, onExtended_old] at htr
        obtain ⟨⟨s', t⟩, hm, heq⟩ := List.mem_map.mp htr
        have h1 : s' = converse s := congrArg Prod.fst heq
        have h2 : oldNode n t = u := congrArg Prod.snd heq
        subst h2
        simp only [env', onExtended_old]
        exact hr.edges s t zv (.inr (.inr (.inr (.inr (.inr (h1 ▸ hm))))))
      · simp only [appendChildren, onExtended_new] at htr; cases htr
  case guards =>
    intro y g hg
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simp only [appendChildren, env', onExtended_old] at hg ⊢; exact hr.guards z g hg
    · simp only [appendChildren, onExtended_new] at hg; cases hg
  case unequal =>
    intro u v huv
    rcases List.mem_append.mp huv with hold | hnew
    · obtain ⟨⟨a, d⟩, hm, heq⟩ := List.mem_map.mp hold
      cases heq
      simp only [env', onExtended_old]; exact hr.unequal a d hm
    · obtain ⟨j, _, hk⟩ := List.mem_flatMap.mp hnew
      obtain ⟨k, _, hres⟩ := List.mem_filterMap.mp hk
      split at hres
      · rename_i hlt; cases hres
        simp only [env', onExtended_new, fresh]
        intro heq
        exact (Nat.ne_of_lt hlt) (nodup_getElem_inj hnd (hlen ▸ j.isLt) (hlen ▸ k.isLt) heq)
      · cases hres
  case noms =>
    intro a y hy
    obtain ⟨⟨a', u⟩, hm, heq⟩ := List.mem_map.mp hy
    cases heq
    simp only [env', onExtended_old]; exact hr.noms a u hm
  case anons =>
    intro k y hy
    obtain ⟨⟨k', u⟩, hm, heq⟩ := List.mem_map.mp hy
    cases heq
    simp only [env', onExtended_old]; exact hr.anons k u hm
  case nnBounds =>
    intro e he z hz hzc
    obtain ⟨⟨u, s, d, ts⟩, hm, rfl⟩ := List.mem_map.mp he
    simp only [env', onExtended_old] at hz
    obtain ⟨o, ho, rfl⟩ := hr.nnBounds (u, s, d, ts) hm z hz hzc
    exact ⟨oldNode n o, List.mem_map.mpr ⟨o, ho, rfl⟩, by simp [env', onExtended_old]⟩
  case keyDisjoint =>
    intro e he y
    obtain ⟨⟨r₁, r₂, dp⟩, hm, rfl⟩ := List.mem_map.mp he
    simp only [env', onExtended_old]
    exact hr.keyDisjoint (r₁, r₂, dp) hm y

theorem appendChildren_within {b : BlockedForest} {rank : Rank} {p : Problem}
    (hw : b.Within rank p) {n : Nat} {x : b.Node} {r : OrientedRole} {c : Concept}
    (hr : r.1 ∈ sroiqRoleNames p) (hc : c ∈ sroiqClos p) :
    (b.appendChildren n x r c).Within rank p := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro y d hd
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simp only [appendChildren, onExtended_old] at hd; exact hw.labels z hd
    · simp only [appendChildren, onExtended_new] at hd
      obtain rfl := List.mem_singleton.mp hd; exact hc
  · intro y g hg
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simp only [appendChildren, onExtended_old] at hg; exact hw.guards z hg
    · simp only [appendChildren, onExtended_new] at hg; cases hg
  · intro y
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simpa [appendChildren, onExtended_old] using hw.roles.1 z
    · refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
      · simp only [appendChildren, onExtended_new] at hs
        rcases r with ⟨rn, _ | _⟩ <;> simp at hs; exact hs ▸ hr
      · simp only [appendChildren, onExtended_new] at hs
        rcases r with ⟨rn, _ | _⟩ <;> simp at hs; exact hs ▸ hr
      · simp only [appendChildren, onExtended_new] at hs; cases hs
  · intro e he
    obtain ⟨⟨s, u, v⟩, hm, rfl⟩ := List.mem_map.mp he
    exact hw.roles.2.1 _ hm
  · intro y e he
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simp only [appendChildren, onExtended_old] at he
      obtain ⟨⟨s, t⟩, hm, rfl⟩ := List.mem_map.mp he
      exact hw.roles.2.2 z _ hm
    · simp only [appendChildren, onExtended_new] at he; cases he

theorem appendChildren_bindings {b : BlockedForest} {p : Problem}
    (hb : b.BindingsValid p) (n : Nat) (x : b.Node) (r : OrientedRole) (c : Concept) :
    (b.appendChildren n x r c).BindingsValid p := by
  constructor
  · intro a ha; obtain ⟨u, hu⟩ := hb.nomComplete a ha
    exact ⟨oldNode n u, List.mem_map.mpr ⟨(a, u), hu, rfl⟩⟩
  · intro k hk; obtain ⟨u, hu⟩ := hb.anonComplete k hk
    exact ⟨oldNode n u, List.mem_map.mpr ⟨(k, u), hu, rfl⟩⟩
  · intro a r₁ r₂ h1 h2
    obtain ⟨⟨a1, u1⟩, hu1, heq1⟩ := List.mem_map.mp h1
    obtain ⟨⟨a2, u2⟩, hu2, heq2⟩ := List.mem_map.mp h2
    cases heq1; cases heq2
    exact congrArg (oldNode n) (hb.nomFunctional _ u1 u2 hu1 hu2)
  · intro k r₁ r₂ h1 h2
    obtain ⟨⟨k1, u1⟩, hu1, heq1⟩ := List.mem_map.mp h1
    obtain ⟨⟨k2, u2⟩, hu2, heq2⟩ := List.mem_map.mp h2
    cases heq1; cases heq2
    exact congrArg (oldNode n) (hb.anonFunctional _ u1 u2 hu1 hu2)

theorem appendChildren_geom {b : BlockedForest} {rank : Rank} {p : Problem}
    (hg : b.ForestGeom rank p) {n : Nat} {x : b.Node}
    (hx : b.depth x ≤ sroiqMaxDepth rank p) (r : OrientedRole) (c : Concept) :
    (b.appendChildren n x r c).ForestGeom rank p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [appendChildren, oldNode, onExtended] using hg.nomLevel0
  · intro a y hy
    obtain ⟨⟨a', u⟩, hm, heq⟩ := List.mem_map.mp hy
    cases heq
    simpa [appendChildren, onExtended_old] using hg.boundNomZero a u hm
  · intro k y hy
    obtain ⟨⟨k', u⟩, hm, heq⟩ := List.mem_map.mp hy
    cases heq
    simpa [appendChildren, onExtended_old] using hg.boundAnonZero k u hm
  · intro y
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · rw [appendChildren_depth_old]; exact hg.depthBound z
    · rw [appendChildren_depth_new]; omega
  · intro y hy
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simp only [appendChildren, onExtended_old] at hy ⊢; exact hg.nomLevelBound z hy
    · simp only [appendChildren, onExtended_new] at hy; cases hy
  · intro y e he
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simp only [appendChildren, onExtended_old] at he
      obtain ⟨⟨s, t⟩, hm, rfl⟩ := List.mem_map.mp he
      rw [appendChildren_depth_old]; simpa [appendChildren, onExtended_old] using hg.toRootBound z _ hm
    · simp only [appendChildren, onExtended_new] at he; cases he

theorem appendChildren_aboxSeeded {b : BlockedForest} {p : Problem}
    (ha : b.ABoxSeeded p) (n : Nat) (x : b.Node) (r : OrientedRole) (c : Concept) :
    (b.appendChildren n x r c).ABoxSeeded p := by
  have boundOld (ind : Individual) (y : (b.appendChildren n x r c).Node)
      (h : (b.appendChildren n x r c).BoundTo ind y) :
      ∃ u, y = oldNode n u ∧ b.BoundTo ind u := by
    cases ind with
    | named a =>
      obtain ⟨⟨a', u⟩, hm, heq⟩ := List.mem_map.mp h
      cases heq; exact ⟨u, rfl, hm⟩
    | anonymous d l =>
      obtain ⟨⟨k', u⟩, hm, heq⟩ := List.mem_map.mp h
      cases heq; exact ⟨u, rfl, hm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [appendChildren, oldNode, onExtended] using ha.root
  · intro ac hm y hy
    obtain ⟨u, rfl, hu⟩ := boundOld ac.1 y hy
    simpa [appendChildren, onExtended_old] using ha.classAssertions ac hm u hu
  · intro rab hm y₁ y₂ h1 h2
    obtain ⟨u₁, rfl, hu1⟩ := boundOld rab.2.1 y₁ h1
    obtain ⟨u₂, rfl, hu2⟩ := boundOld rab.2.2 y₂ h2
    exact appendChildren_edge_old (ha.objAssertions rab hm u₁ u₂ hu1 hu2)
  · intro rab hm y hy
    obtain ⟨u, rfl, hu⟩ := boundOld rab.2.1 y hy
    simpa [appendChildren, onExtended_old] using ha.negObjAssertions rab hm u hu
  · intro ab hm y hy
    obtain ⟨u, rfl, hu⟩ := boundOld ab.1 y hy
    simpa [appendChildren, onExtended_old] using ha.sameInds ab hm u hu
  · intro ab hm y hy
    obtain ⟨u, rfl, hu⟩ := boundOld ab.1 y hy
    simpa [appendChildren, onExtended_old] using ha.diffInds ab hm u hu
  · intro dal hm y hy
    obtain ⟨u, rfl, hu⟩ := boundOld dal.2.1 y hy
    simpa [appendChildren, onExtended_old] using ha.dataAssertions dal hm u hu
  · intro dal hm y hy
    obtain ⟨u, rfl, hu⟩ := boundOld dal.2.1 y hy
    simpa [appendChildren, onExtended_old] using ha.negDataAssertions dal hm u hu

/-! ### NN-rule root generation (`appendNNRoots`) -/

/-- Append `m` fresh root nodes at nominal level `b.nomLevel r + 1` as
exact NN-rule witnesses for `.max n rel c` at root `r`, linked by `rootEdges`
from `r`, labeled `c`, pairwise unequal, and recorded in `nnBounds`. -/
def appendNNRoots (b : BlockedForest) (m : Nat) (r : b.Node) (hr : b.isRoot r = true)
    (rel : OrientedRole) (c : Concept) : BlockedForest where
  size := b.size + m
  isRoot := onExtended b.isRoot (fun _ => true)
  root0 := by simpa [oldNode, onExtended] using b.root0
  nomLevel := onExtended b.nomLevel (fun _ => b.nomLevel r + 1)
  parent := onExtended (fun u => oldNode m (b.parent u)) (fun _ => 0)
  parent_lt := by
    intro y hy
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · rw [onExtended_old] at hy ⊢; exact b.parent_lt z hy
    · rw [onExtended_new] at hy; cases hy
  labels := onExtended b.labels (fun _ => [c])
  guardLabels := onExtended b.guardLabels (fun _ => [])
  down := onExtended b.down (fun _ => [])
  up := onExtended b.up (fun _ => [])
  loops := onExtended b.loops (fun _ => [])
  rootEdges :=
    (b.rootEdges.map fun (s, u, v) => (s, oldNode m u, oldNode m v)) ++
    (List.finRange m).map fun k =>
      if rel.2 then (rel.1, b.newNode k, oldNode m r) else (rel.1, oldNode m r, b.newNode k)
  rootEdges_valid := by
    intro e he
    rcases List.mem_append.mp he with hold | hnew
    · obtain ⟨⟨s, u, v⟩, hm, rfl⟩ := List.mem_map.mp hold
      have ⟨hu, hv, hne⟩ := b.rootEdges_valid _ hm
      exact ⟨by rw [onExtended_old]; exact hu, by rw [onExtended_old]; exact hv,
        fun h => hne (oldNode_inj h)⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hnew
      cases rel.2 <;> simp [onExtended_old, onExtended_new, hr, old_ne_new, Ne.symm (old_ne_new r k)]
  toRoot := onExtended (fun u => (b.toRoot u).map fun (s, t) => (s, oldNode m t)) (fun _ => [])
  toRoot_valid := by
    intro y e he
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · rw [onExtended_old] at he
      obtain ⟨⟨s, t⟩, hm, rfl⟩ := List.mem_map.mp he
      have ⟨hz, ht, hnp⟩ := b.toRoot_valid z _ hm
      exact ⟨by rw [onExtended_old]; exact hz, by rw [onExtended_old]; exact ht,
        by rw [onExtended_old]; exact fun h => hnp (oldNode_inj h)⟩
    · rw [onExtended_new] at he; cases he
  noms := b.noms.map fun (a, u) => (a, oldNode m u)
  noms_valid := by
    intro q hq
    obtain ⟨⟨a, u⟩, hm, rfl⟩ := List.mem_map.mp hq
    rw [onExtended_old]; exact b.noms_valid _ hm
  anons := b.anons.map fun (k, u) => (k, oldNode m u)
  anons_valid := by
    intro q hq
    obtain ⟨⟨k, u⟩, hm, rfl⟩ := List.mem_map.mp hq
    rw [onExtended_old]; exact b.anons_valid _ hm
  unequal := b.unequal.map (fun (u, v) => (oldNode m u, oldNode m v)) ++ freshPairs b m
  nnBounds :=
    (oldNode m r, rel, c, (List.finRange m).map b.newNode) ::
    b.nnBounds.map fun (u, s, d, ts) => (oldNode m u, s, d, ts.map (oldNode m))
  nnBounds_valid := by
    intro e he
    rcases List.mem_cons.mp he with rfl | hold
    · refine ⟨by rw [onExtended_old]; exact hr, fun o ho => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp ho
      simp [onExtended_old, onExtended_new]
    · obtain ⟨⟨u, s, d, ts⟩, hm, rfl⟩ := List.mem_map.mp hold
      have ⟨hu, hts⟩ := b.nnBounds_valid _ hm
      refine ⟨by rw [onExtended_old]; exact hu, fun o ho => ?_⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
      simpa only [onExtended_old] using hts t ht
  blockedBy _ := none
  keyDisjoint := b.keyDisjoint.map fun (r₁, r₂, dp) => (oldNode m r₁, oldNode m r₂, dp)
  keyDisjoint_valid := by
    intro e he
    obtain ⟨⟨r₁, r₂, dp⟩, hm, rfl⟩ := List.mem_map.mp he
    have ⟨hr₁, hr₂⟩ := b.keyDisjoint_valid _ hm
    exact ⟨by rw [onExtended_old]; exact hr₁, by rw [onExtended_old]; exact hr₂⟩

theorem appendNNRoots_depth_old {b : BlockedForest} {m : Nat} {r : b.Node}
    {hr : b.isRoot r = true} {rel : OrientedRole} {c : Concept} (z : b.Node) :
    (b.appendNNRoots m r hr rel c).depth (oldNode m z) = b.depth z := by
  by_cases hrz : b.isRoot z = true
  · have hr' : (b.appendNNRoots m r hr rel c).isRoot (oldNode m z) = true := by
      simpa [appendNNRoots, onExtended_old] using hrz
    rw [depth_root hr', depth_root hrz]
  · have hnr : b.isRoot z = false := Bool.eq_false_iff.mpr hrz
    have hc : b.Child (b.parent z) z := ⟨hnr, rfl⟩
    have hc' : (b.appendNNRoots m r hr rel c).Child (oldNode m (b.parent z)) (oldNode m z) :=
      ⟨by simpa [appendNNRoots, onExtended_old] using hnr,
       by simp [appendNNRoots, onExtended_old]⟩
    rw [depth_child hc, depth_child hc', appendNNRoots_depth_old (b.parent z)]
termination_by z.val
decreasing_by exact b.parent_lt z (Bool.eq_false_iff.mpr hrz)

theorem appendNNRoots_depth_new {b : BlockedForest} {m : Nat} {r : b.Node}
    {hr : b.isRoot r = true} {rel : OrientedRole} {c : Concept} (k : Fin m) :
    (b.appendNNRoots m r hr rel c).depth (b.newNode k) = 0 :=
  depth_root (by simp [appendNNRoots, onExtended_new])

theorem appendNNRoots_realizes {b : BlockedForest} {i : Interpretation datatypeMap}
    {env : b.Node → i.Object} (hreal : b.Realizes i env) {m : Nat} {r : b.Node}
    (hr : b.isRoot r = true) {rel : OrientedRole} {c : Concept}
    {ws : List i.Object} (hlen : ws.length = m) (hnd : ws.Nodup)
    (hspec : ∀ w ∈ ws, holdsOriented i rel (env r) w ∧ holds i w c)
    (hmax : ∀ z : i.Object, holdsOriented i rel (env r) z → holds i z c → z ∈ ws) :
    ∃ env', (b.appendNNRoots m r hr rel c).Realizes i env' := by
  let fresh (k : Fin m) : i.Object := ws[k.val]'(hlen ▸ k.isLt)
  let env' := onExtended env fresh
  refine ⟨env', ?_⟩
  constructor
  case labels =>
    intro y d hd
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simp only [appendNNRoots, env', onExtended_old] at hd ⊢; exact hreal.labels z d hd
    · simp only [appendNNRoots, env', onExtended_new] at hd ⊢
      obtain rfl := List.mem_singleton.mp hd
      exact (hspec _ (List.getElem_mem _)).2
  case edges =>
    intro s u v huv
    rcases huv with ⟨rfl, hl⟩ | ⟨hu, hv, hre⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | htr | htr
    · rcases extended_cases (b := b) u with ⟨z, rfl⟩ | ⟨k, rfl⟩
      · simp only [appendNNRoots, env', onExtended_old] at hl ⊢; exact hreal.edges s z z (.inl ⟨rfl, hl⟩)
      · simp only [appendNNRoots, onExtended_new] at hl; cases hl
    · rcases s with ⟨sn, _ | _⟩
      · rcases List.mem_append.mp hre with hold | hnew
        · obtain ⟨⟨s', a, d⟩, hm, heq⟩ := List.mem_map.mp hold
          cases heq
          simp only [env', onExtended_old]
          exact hreal.edges (sn, false) a d (.inr (.inl ⟨(b.rootEdges_valid _ hm).1, (b.rootEdges_valid _ hm).2.1, hm⟩))
        · obtain ⟨k, _, heq⟩ := List.mem_map.mp hnew
          rcases rel with ⟨rn, _ | _⟩ <;> simp at heq
          · obtain ⟨rfl, rfl, rfl⟩ := heq
            simp only [env', onExtended_old, onExtended_new]
            exact (hspec _ (List.getElem_mem _)).1
          · obtain ⟨rfl, rfl, rfl⟩ := heq
            simp only [env', onExtended_old, onExtended_new]
            exact (orientation_flip i (sn, false) _ _).mp (hspec _ (List.getElem_mem _)).1
      · rcases List.mem_append.mp hre with hold | hnew
        · obtain ⟨⟨s', a, d⟩, hm, heq⟩ := List.mem_map.mp hold
          cases heq
          simp only [env', onExtended_old]
          exact hreal.edges (sn, true) d a (.inr (.inl ⟨(b.rootEdges_valid _ hm).2.1, (b.rootEdges_valid _ hm).1, hm⟩))
        · obtain ⟨k, _, heq⟩ := List.mem_map.mp hnew
          rcases rel with ⟨rn, _ | _⟩ <;> simp at heq
          · obtain ⟨rfl, rfl, rfl⟩ := heq
            simp only [env', onExtended_old, onExtended_new]
            exact (orientation_flip i (sn, false) _ _).mpr (hspec _ (List.getElem_mem _)).1
          · obtain ⟨rfl, rfl, rfl⟩ := heq
            simp only [env', onExtended_old, onExtended_new]
            exact (hspec _ (List.getElem_mem _)).1
    · rcases extended_cases (b := b) v with ⟨zv, rfl⟩ | ⟨k, rfl⟩
      · rcases extended_cases (b := b) u with ⟨zu, rfl⟩ | ⟨k', rfl⟩
        · simp only [env', onExtended_old]
          have hco : b.Child zu zv := ⟨by simpa [appendNNRoots, onExtended_old] using hc.1,
            oldNode_inj (by simpa [appendNNRoots, onExtended_old] using hc.2)⟩
          have hdo : b.Down s zv := by rcases s with ⟨s, _ | _⟩ <;> simpa [Down, appendNNRoots, onExtended_old] using hd
          exact hreal.edges s zu zv (.inr (.inr (.inl ⟨hco, hdo⟩)))
        · have := hc.2; simp only [appendNNRoots, onExtended_old] at this
          exact (old_ne_new _ _ this).elim
      · have := hc.1; simp [appendNNRoots, onExtended_new] at this
    · rcases extended_cases (b := b) u with ⟨zu, rfl⟩ | ⟨k, rfl⟩
      · rcases extended_cases (b := b) v with ⟨zv, rfl⟩ | ⟨k', rfl⟩
        · simp only [env', onExtended_old]
          have hco : b.Child zv zu := ⟨by simpa [appendNNRoots, onExtended_old] using hc.1,
            oldNode_inj (by simpa [appendNNRoots, onExtended_old] using hc.2)⟩
          have hdo : b.Down (converse s) zu := by
            rcases s with ⟨s, _ | _⟩ <;> simpa [Down, converse, appendNNRoots, onExtended_old] using hd
          exact hreal.edges s zu zv (.inr (.inr (.inr (.inl ⟨hco, hdo⟩))))
        · have := hc.2; simp only [appendNNRoots, onExtended_old] at this
          exact (old_ne_new _ _ this).elim
      · have := hc.1; simp [appendNNRoots, onExtended_new] at this
    · rcases extended_cases (b := b) u with ⟨zu, rfl⟩ | ⟨k, rfl⟩
      · simp only [appendNNRoots, onExtended_old] at htr
        obtain ⟨⟨s', t⟩, hm, heq⟩ := List.mem_map.mp htr
        cases heq
        simp only [env', onExtended_old]
        exact hreal.edges s' zu t (.inr (.inr (.inr (.inr (.inl hm)))))
      · simp only [appendNNRoots, onExtended_new] at htr; cases htr
    · rcases extended_cases (b := b) v with ⟨zv, rfl⟩ | ⟨k, rfl⟩
      · simp only [appendNNRoots, onExtended_old] at htr
        obtain ⟨⟨s', t⟩, hm, heq⟩ := List.mem_map.mp htr
        have h1 : s' = converse s := congrArg Prod.fst heq
        have h2 : oldNode m t = u := congrArg Prod.snd heq
        subst h2
        simp only [env', onExtended_old]
        exact hreal.edges s t zv (.inr (.inr (.inr (.inr (.inr (h1 ▸ hm))))))
      · simp only [appendNNRoots, onExtended_new] at htr; cases htr
  case guards =>
    intro y g hg
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simp only [appendNNRoots, env', onExtended_old] at hg ⊢; exact hreal.guards z g hg
    · simp only [appendNNRoots, onExtended_new] at hg; cases hg
  case unequal =>
    intro u v huv
    rcases List.mem_append.mp huv with hold | hnew
    · obtain ⟨⟨a, d⟩, hm, heq⟩ := List.mem_map.mp hold
      cases heq
      simp only [env', onExtended_old]; exact hreal.unequal a d hm
    · obtain ⟨j, _, hk⟩ := List.mem_flatMap.mp hnew
      obtain ⟨k, _, hres⟩ := List.mem_filterMap.mp hk
      split at hres
      · rename_i hlt; cases hres
        simp only [env', onExtended_new, fresh]
        intro heq
        exact (Nat.ne_of_lt hlt) (nodup_getElem_inj hnd (hlen ▸ j.isLt) (hlen ▸ k.isLt) heq)
      · cases hres
  case noms =>
    intro a y hy
    obtain ⟨⟨a', u⟩, hm, heq⟩ := List.mem_map.mp hy
    cases heq
    simp only [env', onExtended_old]; exact hreal.noms a u hm
  case anons =>
    intro k y hy
    obtain ⟨⟨k', u⟩, hm, heq⟩ := List.mem_map.mp hy
    cases heq
    simp only [env', onExtended_old]; exact hreal.anons k u hm
  case nnBounds =>
    intro e he z hz hzc
    rcases List.mem_cons.mp he with rfl | hold
    · simp only [env', onExtended_old] at hz
      have hzm : z ∈ ws := hmax z hz hzc
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hzm
      exact ⟨b.newNode ⟨idx, hlen ▸ hidx⟩, List.mem_map.mpr ⟨⟨idx, hlen ▸ hidx⟩, List.mem_finRange _, rfl⟩,
        by simp [env', onExtended_new, fresh]⟩
    · obtain ⟨⟨u, s, d, ts⟩, hm, rfl⟩ := List.mem_map.mp hold
      simp only [env', onExtended_old] at hz
      obtain ⟨o, ho, rfl⟩ := hreal.nnBounds (u, s, d, ts) hm z hz hzc
      exact ⟨oldNode m o, List.mem_map.mpr ⟨o, ho, rfl⟩, by simp [env', onExtended_old]⟩
  case keyDisjoint =>
    intro e he y
    obtain ⟨⟨r₁, r₂, dp⟩, hm, rfl⟩ := List.mem_map.mp he
    simp only [env', onExtended_old]
    exact hreal.keyDisjoint (r₁, r₂, dp) hm y

theorem appendNNRoots_within {b : BlockedForest} {rank : Rank} {p : Problem}
    (hw : b.Within rank p) {m : Nat} {r : b.Node} (hr : b.isRoot r = true)
    {rel : OrientedRole} {c : Concept}
    (hrel : rel.1 ∈ sroiqRoleNames p) (hc : c ∈ sroiqClos p) :
    (b.appendNNRoots m r hr rel c).Within rank p := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro y d hd
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simp only [appendNNRoots, onExtended_old] at hd; exact hw.labels z hd
    · simp only [appendNNRoots, onExtended_new] at hd
      obtain rfl := List.mem_singleton.mp hd; exact hc
  · intro y g hg
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simp only [appendNNRoots, onExtended_old] at hg; exact hw.guards z hg
    · simp only [appendNNRoots, onExtended_new] at hg; cases hg
  · intro y
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simpa [appendNNRoots, onExtended_old] using hw.roles.1 z
    · exact ⟨fun _ h => by simp [appendNNRoots, onExtended_new] at h,
        fun _ h => by simp [appendNNRoots, onExtended_new] at h,
        fun _ h => by simp [appendNNRoots, onExtended_new] at h⟩
  · intro e he
    rcases List.mem_append.mp he with hold | hnew
    · obtain ⟨⟨s, u, v⟩, hm, rfl⟩ := List.mem_map.mp hold; exact hw.roles.2.1 _ hm
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hnew; cases rel.2 <;> exact hrel
  · intro y e he
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simp only [appendNNRoots, onExtended_old] at he
      obtain ⟨⟨s, t⟩, hm, rfl⟩ := List.mem_map.mp he; exact hw.roles.2.2 z _ hm
    · simp only [appendNNRoots, onExtended_new] at he; cases he

theorem appendNNRoots_bindings {b : BlockedForest} {p : Problem}
    (hb : b.BindingsValid p) (m : Nat) (r : b.Node) (hr : b.isRoot r = true)
    (rel : OrientedRole) (c : Concept) :
    (b.appendNNRoots m r hr rel c).BindingsValid p := by
  constructor
  · intro a ha; obtain ⟨u, hu⟩ := hb.nomComplete a ha
    exact ⟨oldNode m u, List.mem_map.mpr ⟨(a, u), hu, rfl⟩⟩
  · intro k hk; obtain ⟨u, hu⟩ := hb.anonComplete k hk
    exact ⟨oldNode m u, List.mem_map.mpr ⟨(k, u), hu, rfl⟩⟩
  · intro a r₁ r₂ h1 h2
    obtain ⟨⟨a1, u1⟩, hu1, heq1⟩ := List.mem_map.mp h1
    obtain ⟨⟨a2, u2⟩, hu2, heq2⟩ := List.mem_map.mp h2
    cases heq1; cases heq2
    exact congrArg (oldNode m) (hb.nomFunctional _ u1 u2 hu1 hu2)
  · intro k r₁ r₂ h1 h2
    obtain ⟨⟨k1, u1⟩, hu1, heq1⟩ := List.mem_map.mp h1
    obtain ⟨⟨k2, u2⟩, hu2, heq2⟩ := List.mem_map.mp h2
    cases heq1; cases heq2
    exact congrArg (oldNode m) (hb.anonFunctional _ u1 u2 hu1 hu2)

theorem appendNNRoots_geom {b : BlockedForest} {rank : Rank} {p : Problem}
    (hg : b.ForestGeom rank p) {m : Nat} {r : b.Node} (hr : b.isRoot r = true)
    (hlvl : b.nomLevel r + 1 ≤ sroiqMaxDepth rank p) (rel : OrientedRole) (c : Concept) :
    (b.appendNNRoots m r hr rel c).ForestGeom rank p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [appendNNRoots, oldNode, onExtended] using hg.nomLevel0
  · intro a y hy
    obtain ⟨⟨a', u⟩, hm, heq⟩ := List.mem_map.mp hy
    cases heq
    simpa [appendNNRoots, onExtended_old] using hg.boundNomZero a u hm
  · intro k y hy
    obtain ⟨⟨k', u⟩, hm, heq⟩ := List.mem_map.mp hy
    cases heq
    simpa [appendNNRoots, onExtended_old] using hg.boundAnonZero k u hm
  · intro y
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · rw [appendNNRoots_depth_old]; exact hg.depthBound z
    · rw [appendNNRoots_depth_new]; exact Nat.zero_le _
  · intro y hy
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simp only [appendNNRoots, onExtended_old] at hy ⊢; exact hg.nomLevelBound z hy
    · simp only [appendNNRoots, onExtended_new]; exact hlvl
  · intro y e he
    rcases extended_cases (b := b) y with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · simp only [appendNNRoots, onExtended_old] at he
      obtain ⟨⟨s, t⟩, hm, rfl⟩ := List.mem_map.mp he
      rw [appendNNRoots_depth_old]; simpa [appendNNRoots, onExtended_old] using hg.toRootBound z _ hm
    · simp only [appendNNRoots, onExtended_new] at he; cases he

theorem appendNNRoots_aboxSeeded {b : BlockedForest} {p : Problem}
    (ha : b.ABoxSeeded p) (m : Nat) (r : b.Node) (hr : b.isRoot r = true)
    (rel : OrientedRole) (c : Concept) :
    (b.appendNNRoots m r hr rel c).ABoxSeeded p := by
  have boundOld (ind : Individual) (y : (b.appendNNRoots m r hr rel c).Node)
      (h : (b.appendNNRoots m r hr rel c).BoundTo ind y) :
      ∃ u, y = oldNode m u ∧ b.BoundTo ind u := by
    cases ind with
    | named a =>
      obtain ⟨⟨a', u⟩, hm, heq⟩ := List.mem_map.mp h
      cases heq; exact ⟨u, rfl, hm⟩
    | anonymous d l =>
      obtain ⟨⟨k', u⟩, hm, heq⟩ := List.mem_map.mp h
      cases heq; exact ⟨u, rfl, hm⟩
  have edgeOld (s : OrientedRole) (u v : b.Node) (he : b.Edge s u v) :
      (b.appendNNRoots m r hr rel c).Edge s (oldNode m u) (oldNode m v) := by
    rcases he with ⟨rfl, h⟩ | ⟨hu, hv, h⟩ | ⟨hc, h⟩ | ⟨hc, h⟩ | h | h
    · exact .inl ⟨rfl, by simpa [appendNNRoots, onExtended_old] using h⟩
    · refine .inr (.inl ⟨by simpa [appendNNRoots, onExtended_old] using hu,
        by simpa [appendNNRoots, onExtended_old] using hv, ?_⟩)
      rcases s with ⟨s, _ | _⟩ <;> exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)
    · refine .inr (.inr (.inl ⟨⟨by simpa [appendNNRoots, onExtended_old] using hc.1,
        by simp [appendNNRoots, onExtended_old, hc.2]⟩, ?_⟩))
      rcases s with ⟨s, _ | _⟩ <;> simpa [Down, appendNNRoots, onExtended_old] using h
    · refine .inr (.inr (.inr (.inl ⟨⟨by simpa [appendNNRoots, onExtended_old] using hc.1,
        by simp [appendNNRoots, onExtended_old, hc.2]⟩, ?_⟩)))
      rcases s with ⟨s, _ | _⟩ <;> simpa [Down, converse, appendNNRoots, onExtended_old] using h
    · refine .inr (.inr (.inr (.inr (.inl ?_))))
      simp only [appendNNRoots, onExtended_old]
      exact List.mem_map.mpr ⟨(s, v), h, rfl⟩
    · refine .inr (.inr (.inr (.inr (.inr ?_))))
      simp only [appendNNRoots, onExtended_old]
      exact List.mem_map.mpr ⟨(converse s, u), h, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [appendNNRoots, oldNode, onExtended] using ha.root
  · intro ac hm y hy
    obtain ⟨u, rfl, hu⟩ := boundOld ac.1 y hy
    simpa [appendNNRoots, onExtended_old] using ha.classAssertions ac hm u hu
  · intro rab hm y₁ y₂ h1 h2
    obtain ⟨u₁, rfl, hu1⟩ := boundOld rab.2.1 y₁ h1
    obtain ⟨u₂, rfl, hu2⟩ := boundOld rab.2.2 y₂ h2
    exact edgeOld (rab.1, false) u₁ u₂ (ha.objAssertions rab hm u₁ u₂ hu1 hu2)
  · intro rab hm y hy
    obtain ⟨u, rfl, hu⟩ := boundOld rab.2.1 y hy
    simpa [appendNNRoots, onExtended_old] using ha.negObjAssertions rab hm u hu
  · intro ab hm y hy
    obtain ⟨u, rfl, hu⟩ := boundOld ab.1 y hy
    simpa [appendNNRoots, onExtended_old] using ha.sameInds ab hm u hu
  · intro ab hm y hy
    obtain ⟨u, rfl, hu⟩ := boundOld ab.1 y hy
    simpa [appendNNRoots, onExtended_old] using ha.diffInds ab hm u hu
  · intro dal hm y hy
    obtain ⟨u, rfl, hu⟩ := boundOld dal.2.1 y hy
    simpa [appendNNRoots, onExtended_old] using ha.dataAssertions dal hm u hu
  · intro dal hm y hy
    obtain ⟨u, rfl, hu⟩ := boundOld dal.2.1 y hy
    simpa [appendNNRoots, onExtended_old] using ha.negDataAssertions dal hm u hu


end BlockedForest
end Termination
end Sabrina.OWL2.SROIQD
