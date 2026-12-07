import Sabrina.Kernel.SaturationSoundness.PathConsequences

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph

variable {p : Problem}

/-! ### 5. `StateSound` invariant and state-operation preservation -/

theorem atLeast_of_le {α : Type} {m n : Nat} {P : α → Prop}
    (h : AtLeast m P) (hle : n ≤ m) : AtLeast n P := by
  obtain ⟨xs, hlen, hnd, hall⟩ := h
  refine ⟨xs.take n, ?_, hnd.take, fun y hy => hall y (List.mem_of_mem_take hy)⟩
  rw [List.length_take, hlen]; exact Nat.min_eq_left hle

theorem atLeast_one_exists {α : Type} {n : Nat} {P : α → Prop}
    (h : AtLeast n P) (hpos : 1 ≤ n) : ∃ y, P y := by
  obtain ⟨xs, hlen, _, hall⟩ := h
  cases xs with
  | nil => simp at hlen; omega
  | cons y _ => exact ⟨y, hall y (by simp)⟩

theorem atLeast_two_singleton_false {α : Type} {n : Nat} {P : α → Prop} {a : α}
    (h : AtLeast n P) (hgt : n > 1) (hsing : ∀ y, P y → y = a) : False := by
  obtain ⟨xs, hlen, hnd, hall⟩ := h
  cases xs with
  | nil => simp at hlen; omega
  | cons y₁ rest =>
    cases rest with
    | nil => simp at hlen; omega
    | cons y₂ tl =>
      have hne : y₁ ≠ y₂ := by
        have hnotmem := (List.nodup_cons.mp hnd).1
        intro heq; subst heq; exact hnotmem (by simp)
      have e1 : y₁ = a := hsing y₁ (hall y₁ (by simp))
      have e2 : y₂ = a := hsing y₂ (hall y₂ (by simp))
      exact hne (e1.trans e2.symm)

def nodePremise (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (rep : Array Nat) (scopeOf : Nat → List Nat) (v : Nat) (x : i.Object) : Prop :=
  holds i x (c.concept (rep.getD v 0)) ∧ ∀ g ∈ scopeOf v, holds i x (c.concept g)

structure StateSoundWith (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    (st : State) (scopeOf : Nat → List Nat) : Prop where
  universalsSize : st.universals.size = st.rep.size
  functionalSize : st.functional.size = st.rep.size
  loopsSize : st.loops.size = st.rep.size
  labelsSize : st.labels.size = st.rep.size
  labelListSize : st.labelList.size = st.rep.size
  outSize : st.out.size = st.rep.size
  innSize : st.inn.size = st.rep.size
  clashedSize : st.clashed.size = st.rep.size
  nodeOfSound : ∀ (f v : Nat), st.nodeOf[f]? = some v →
    v < st.rep.size ∧ st.rep.getD v 0 = f ∧ scopeOf v = []
  scopedNodesSound : ∀ (f : Nat) (scope : Array Nat) (v : Nat), st.scopedNodes[(f, scope)]? = some v →
    v < st.rep.size ∧ st.rep.getD v 0 = f ∧ scopeOf v = scope.toList
  labelsSound : ∀ v, v < st.rep.size → ∀ j ∈ st.labels.getD v {},
    ∀ x, nodePremise c i st.rep scopeOf v x → holds i x (c.concept j)
  labelListSub : ∀ v, v < st.rep.size → ∀ j ∈ (st.labelList.getD v #[]).toList,
    j ∈ st.labels.getD v {}
  clashedSound : ∀ v, v < st.rep.size → st.clashed.getD v false = true →
    ∀ x, ¬ nodePremise c i st.rep scopeOf v x
  loopsSound : ∀ v, v < st.rep.size → ∀ r ∈ st.loops.getD v {},
    ∀ x, nodePremise c i st.rep scopeOf v x → holdsOriented i (c.role r) x x
  universalsSound : ∀ v, v < st.rep.size → ∀ rg ∈ (st.universals.getD v #[]).toList,
    ∀ x, nodePremise c i st.rep scopeOf v x →
      ∀ y, holdsOriented i (c.role rg.1) x y → holds i y (c.concept rg.2)
  functionalSound : ∀ v, v < st.rep.size → ∀ rd ∈ (st.functional.getD v #[]).toList,
    ∀ x, nodePremise c i st.rep scopeOf v x →
      holds i x (.max 1 (c.role rd.1) (c.concept rd.2))
  outCountSound : ∀ v, v < st.rep.size → ∀ e ∈ (st.out.getD v #[]).toList,
    e.target < st.rep.size ∧ e.group < (st.out.getD v #[]).size ∧
    (∀ x, nodePremise c i st.rep scopeOf v x →
      AtLeast e.count (fun y => holdsOriented i (c.role e.role) x y ∧ holds i y (c.concept e.filler)))
  outGroupSound : ∀ v, v < st.rep.size → ∀ g,
    (∃ e ∈ (st.out.getD v #[]).toList, e.group = g) →
    ∀ x, nodePremise c i st.rep scopeOf v x →
      ∃ y, ∀ e ∈ (st.out.getD v #[]).toList, e.group = g →
        holdsOriented i (c.role e.role) x y ∧ holds i y (c.concept e.filler) ∧
        nodePremise c i st.rep scopeOf e.target y
  innSound : ∀ w, w < st.rep.size → ∀ rv ∈ (st.inn.getD w #[]).toList,
    rv.2 < st.rep.size ∧
    (∀ x, nodePremise c i st.rep scopeOf rv.2 x →
      ∃ y, holdsOriented i (c.role rv.1) x y ∧ nodePremise c i st.rep scopeOf w y)
  nominalWatchSound : ∀ v u, u ∈ (st.nominalWatch.getD v #[]).toList →
    v < st.rep.size ∧ u < st.rep.size ∧
    (∀ x, nodePremise c i st.rep scopeOf u x → nodePremise c i st.rep scopeOf v x)
  disjWatchSound : ∀ w u d, (u, d) ∈ (st.disjWatch.getD w #[]).toList →
    w < st.rep.size ∧ u < st.rep.size ∧
    (∀ x, nodePremise c i st.rep scopeOf u x → holds i x (c.concept d)) ∧
    (∀ l r, c.table.nodes.getD d .top = .disj l r →
      st.nodeOf[l]? = some w ∨ st.nodeOf[r]? = some w)
  queueSound : st.queue.nodes.size = st.queue.labels.size ∧
    ∀ k, k < st.queue.nodes.size →
      st.queue.nodes[k]! < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf st.queue.nodes[k]! x → holds i x (c.concept st.queue.labels[k]!))
  pathFactsSound : ∀ v k, k ∈ st.pathFacts.getD v {} →
    v < st.rep.size ∧
    (∀ x, nodePremise c i st.rep scopeOf v x →
      ∃ y, spec.rel (unpackPathQ k) x y ∧ spec.queryPred (unpackPathF k) y)
  pathQueueSound : st.pathQueue.nodes.size = st.pathQueue.states.size ∧
    st.pathQueue.nodes.size = st.pathQueue.queries.size ∧
    ∀ k, k < st.pathQueue.nodes.size →
      st.pathQueue.nodes[k]! < st.rep.size ∧
      (∀ x, nodePremise c i st.rep scopeOf st.pathQueue.nodes[k]! x →
        ∃ y, spec.rel st.pathQueue.states[k]! x y ∧ spec.queryPred st.pathQueue.queries[k]! y)

structure ExtendsState (st st' : State) (scopeOf scopeOf' : Nat → List Nat) : Prop where
  sizeLe : st.rep.size ≤ st'.rep.size
  repEq : ∀ u, u < st.rep.size → st'.rep.getD u 0 = st.rep.getD u 0
  scopeEq : ∀ u, u < st.rep.size → scopeOf' u = scopeOf u
  nodeOfMono : ∀ (k w : Nat), st.nodeOf[k]? = some w → st'.nodeOf[k]? = some w
  labelsEq : ∀ u, u < st.rep.size → st'.labels.getD u {} = st.labels.getD u {}
  labelListEq : ∀ u, u < st.rep.size → st'.labelList.getD u #[] = st.labelList.getD u #[]
  outEq : ∀ u, u < st.rep.size → st'.out.getD u #[] = st.out.getD u #[]
  universalsEq : ∀ u, u < st.rep.size → st'.universals.getD u #[] = st.universals.getD u #[]
  functionalEq : ∀ u, u < st.rep.size → st'.functional.getD u #[] = st.functional.getD u #[]
  loopsEq : ∀ u, u < st.rep.size → st'.loops.getD u {} = st.loops.getD u {}

theorem ExtendsState.refl (st : State) (scopeOf : Nat → List Nat) :
    ExtendsState st st scopeOf scopeOf :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl⟩

theorem ExtendsState.trans {st₁ st₂ st₃ : State} {s₁ s₂ s₃ : Nat → List Nat}
    (h12 : ExtendsState st₁ st₂ s₁ s₂) (h23 : ExtendsState st₂ st₃ s₂ s₃) :
    ExtendsState st₁ st₃ s₁ s₃ :=
  ⟨Nat.le_trans h12.sizeLe h23.sizeLe,
   fun u hu => (h23.repEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.repEq u hu),
   fun u hu => (h23.scopeEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.scopeEq u hu),
   fun k w h => h23.nodeOfMono k w (h12.nodeOfMono k w h),
   fun u hu => (h23.labelsEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.labelsEq u hu),
   fun u hu => (h23.labelListEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.labelListEq u hu),
   fun u hu => (h23.outEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.outEq u hu),
   fun u hu => (h23.universalsEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.universalsEq u hu),
   fun u hu => (h23.functionalEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.functionalEq u hu),
   fun u hu => (h23.loopsEq u (Nat.lt_of_lt_of_le hu h12.sizeLe)).trans (h12.loopsEq u hu)⟩

theorem ExtendsState.nodePremise_iff {c : CoreTBox p} {dm : DatatypeMap} {i : Interpretation dm}
    {st st' : State} {s s' : Nat → List Nat} (hext : ExtendsState st st' s s')
    {u : Nat} (hu : u < st.rep.size) (x : i.Object) :
    nodePremise c i st'.rep s' u x ↔ nodePremise c i st.rep s u x := by
  simp only [nodePremise, hext.repEq u hu, hext.scopeEq u hu]

theorem StateSoundWith.labelListSound {c : CoreTBox p} {dm : DatatypeMap} {i : Interpretation dm}
    {paths : PathConsequences} {spec : PathSpec paths c i} {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v : Nat} (hv : v < st.rep.size)
    {j : Nat} (hj : j ∈ (st.labelList.getD v #[]).toList) (x : i.Object)
    (hx : nodePremise c i st.rep scopeOf v x) : holds i x (c.concept j) :=
  hs.labelsSound v hv j (hs.labelListSub v hv j hj) x hx

theorem stateSoundWith_empty (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i) :
    StateSoundWith c i spec ({} : State) (fun _ => []) where
  universalsSize := rfl
  functionalSize := rfl
  loopsSize := rfl
  labelsSize := rfl
  labelListSize := rfl
  outSize := rfl
  innSize := rfl
  clashedSize := rfl
  nodeOfSound := fun _ _ h => by simp at h
  scopedNodesSound := fun _ _ _ h => by simp at h
  labelsSound := fun _ h => by simp at h
  labelListSub := fun _ h => by simp at h
  clashedSound := fun _ h => by simp at h
  loopsSound := fun _ h => by simp at h
  universalsSound := fun _ h => by simp at h
  functionalSound := fun _ h => by simp at h
  outCountSound := fun _ h => by simp at h
  outGroupSound := fun _ h => by simp at h
  innSound := fun _ h => by simp at h
  nominalWatchSound := fun _ _ h => by simp at h
  disjWatchSound := fun _ _ _ h => by simp at h
  queueSound := ⟨rfl, fun _ h => by cases h⟩
  pathFactsSound := fun _ _ h => by simp at h
  pathQueueSound := ⟨rfl, rfl, fun _ h => by cases h⟩

theorem array_getD_push_lt {α : Type} (xs : Array α) (a d : α) {u : Nat} (hu : u < xs.size) :
    (xs.push a).getD u d = xs.getD u d := by
  have hne : u ≠ xs.size := Nat.ne_of_lt hu
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hu, hne]

theorem array_getD_push_self {α : Type} (xs : Array α) (a d : α) :
    (xs.push a).getD xs.size d = a := by
  simp [Array.getD_eq_getD_getElem?]

theorem ensureWitness_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf)
    (f : Nat) (scope initial : Array Nat)
    (hinit : ∀ tp ∈ initial.toList, ∀ x, holds i x (c.concept tp)) :
    ∃ scopeOf',
      let res := st.ensureWitness f scope initial
      StateSoundWith c i spec res.2 scopeOf' ∧
      ExtendsState st res.2 scopeOf scopeOf' ∧
      res.1 < res.2.rep.size ∧
      res.2.rep.getD res.1 0 = f ∧
      scopeOf' res.1 = scope.toList := by
  unfold State.ensureWitness
  dsimp only
  cases hexist : (if scope.isEmpty then st.nodeOf[f]? else st.scopedNodes[(f, scope)]?) with
  | some v =>
    refine ⟨scopeOf, ?_, ExtendsState.refl st scopeOf, ?_, ?_, ?_⟩
    · simp only [Id.run_pure]; exact hs
    · simp only [Id.run_pure]
      by_cases hemp : scope.isEmpty = true
      · simp only [hemp, ↓reduceIte] at hexist; exact (hs.nodeOfSound f v hexist).1
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hexist; exact (hs.scopedNodesSound f scope v hexist).1
    · simp only [Id.run_pure]
      by_cases hemp : scope.isEmpty = true
      · simp only [hemp, ↓reduceIte] at hexist; exact (hs.nodeOfSound f v hexist).2.1
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hexist; exact (hs.scopedNodesSound f scope v hexist).2.1
    · simp only [Id.run_pure]
      by_cases hemp : scope.isEmpty = true
      · simp only [hemp, ↓reduceIte] at hexist
        have hnil : scope.toList = [] := by
          have : scope.size = 0 := by simpa [Array.isEmpty] using hemp
          exact List.eq_nil_of_length_eq_zero (by simpa using this)
        rw [hnil]; exact (hs.nodeOfSound f v hexist).2.2
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hexist; exact (hs.scopedNodesSound f scope v hexist).2.2
  | none =>
    let v := st.rep.size
    let scopeOf' : Nat → List Nat := fun u => if u = v then scope.toList else scopeOf u
    refine ⟨scopeOf', ?_⟩
    have hbase : ∀ (st0 : State),
        st0 = (if scope.isEmpty then
          { st with
            rep := st.rep.push f, universals := st.universals.push #[], functional := st.functional.push #[]
            loops := st.loops.push {}
            nominalWatch := st.nominalWatch.push #[], disjWatch := st.disjWatch.push #[], pathFacts := st.pathFacts.push {}
            labels := st.labels.push {}, labelList := st.labelList.push #[]
            out := st.out.push #[], inn := st.inn.push #[], clashed := st.clashed.push false
            queue := st.queue.push v f
            nodeOf := st.nodeOf.insert f v }
        else
          { st with
            rep := st.rep.push f, universals := st.universals.push #[], functional := st.functional.push #[]
            loops := st.loops.push {}
            nominalWatch := st.nominalWatch.push #[], disjWatch := st.disjWatch.push #[], pathFacts := st.pathFacts.push {}
            labels := st.labels.push {}, labelList := st.labelList.push #[]
            out := st.out.push #[], inn := st.inn.push #[], clashed := st.clashed.push false
            queue := st.queue.push v f
            scopedNodes := st.scopedNodes.insert (f, scope) v }) →
        StateSoundWith c i spec st0 scopeOf' ∧ ExtendsState st st0 scopeOf scopeOf' ∧
        v < st0.rep.size ∧ st0.rep.getD v 0 = f ∧ scopeOf' v = scope.toList := by
      intro st0 hst0
      have hrepEq0 : st0.rep = st.rep.push f := by subst hst0; split <;> rfl
      have hunivEq0 : st0.universals = st.universals.push #[] := by subst hst0; split <;> rfl
      have hfuncEq0 : st0.functional = st.functional.push #[] := by subst hst0; split <;> rfl
      have hloopsEq0 : st0.loops = st.loops.push {} := by subst hst0; split <;> rfl
      have hlabEq0 : st0.labels = st.labels.push {} := by subst hst0; split <;> rfl
      have hllEq0 : st0.labelList = st.labelList.push #[] := by subst hst0; split <;> rfl
      have houtEq0 : st0.out = st.out.push #[] := by subst hst0; split <;> rfl
      have hinnEq0 : st0.inn = st.inn.push #[] := by subst hst0; split <;> rfl
      have hclEq0 : st0.clashed = st.clashed.push false := by subst hst0; split <;> rfl
      have hqEq0 : st0.queue = st.queue.push v f := by subst hst0; split <;> rfl
      have hnwEq0 : st0.nominalWatch = st.nominalWatch.push #[] := by subst hst0; split <;> rfl
      have hdwEq0 : st0.disjWatch = st.disjWatch.push #[] := by subst hst0; split <;> rfl
      have hpfEq0 : st0.pathFacts = st.pathFacts.push {} := by subst hst0; split <;> rfl
      have hpqEq0 : st0.pathQueue = st.pathQueue := by subst hst0; split <;> rfl
      have hsz0 : st0.rep.size = v + 1 := by simp [hrepEq0, v]
      have hnodeOfMono : ∀ (k w : Nat), st.nodeOf[k]? = some w → st0.nodeOf[k]? = some w := by
        intro k w hk
        subst hst0
        by_cases hemp : scope.isEmpty = true
        · simp only [hemp, ↓reduceIte] at hexist ⊢
          have hne : (f == k) = false := by
            apply beq_false_of_ne; intro hfk; subst hfk; rw [hk] at hexist; cases hexist
          simp [Std.HashMap.getElem?_insert, hne, hk]
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte]; exact hk
      have hext0 : ExtendsState st st0 scopeOf scopeOf' :=
        { sizeLe := by rw [hsz0]; omega
          repEq := fun u hu => by rw [hrepEq0]; exact array_getD_push_lt _ _ _ hu
          scopeEq := fun u hu => by simp [scopeOf', show u ≠ v by omega]
          nodeOfMono := hnodeOfMono
          labelsEq := fun u hu => by rw [hlabEq0]; exact array_getD_push_lt _ _ _ (hs.labelsSize ▸ hu)
          labelListEq := fun u hu => by rw [hllEq0]; exact array_getD_push_lt _ _ _ (hs.labelListSize ▸ hu)
          outEq := fun u hu => by rw [houtEq0]; exact array_getD_push_lt _ _ _ (hs.outSize ▸ hu)
          universalsEq := fun u hu => by rw [hunivEq0]; exact array_getD_push_lt _ _ _ (hs.universalsSize ▸ hu)
          functionalEq := fun u hu => by rw [hfuncEq0]; exact array_getD_push_lt _ _ _ (hs.functionalSize ▸ hu)
          loopsEq := fun u hu => by rw [hloopsEq0]; exact array_getD_push_lt _ _ _ (hs.loopsSize ▸ hu) }
      have hrepV : st0.rep.getD v 0 = f := by rw [hrepEq0]; exact array_getD_push_self _ _ _
      have hscV : scopeOf' v = scope.toList := by simp [scopeOf']
      refine ⟨?_, hext0, by rw [hsz0]; omega, hrepV, hscV⟩
      refine {
        universalsSize := by simp [hunivEq0, hrepEq0, hs.universalsSize]
        functionalSize := by simp [hfuncEq0, hrepEq0, hs.functionalSize]
        loopsSize := by simp [hloopsEq0, hrepEq0, hs.loopsSize]
        labelsSize := by simp [hlabEq0, hrepEq0, hs.labelsSize]
        labelListSize := by simp [hllEq0, hrepEq0, hs.labelListSize]
        outSize := by simp [houtEq0, hrepEq0, hs.outSize]
        innSize := by simp [hinnEq0, hrepEq0, hs.innSize]
        clashedSize := by simp [hclEq0, hrepEq0, hs.clashedSize]
        nodeOfSound := by
          intro k w hkw
          subst hst0
          by_cases hemp : scope.isEmpty = true
          · simp only [hemp, ↓reduceIte] at hkw
            rw [Std.HashMap.getElem?_insert] at hkw
            by_cases hfk : (f == k) = true
            · simp only [hfk, ↓reduceIte, Option.some.injEq] at hkw
              subst hkw
              have hfeq : f = k := beq_iff_eq.mp hfk
              subst hfeq
              have hnil : scope.toList = [] := by
                have : scope.size = 0 := by simpa [Array.isEmpty] using hemp
                exact List.eq_nil_of_length_eq_zero (by simpa using this)
              exact ⟨by rw [hsz0]; omega, hrepV, by rw [hscV, hnil]⟩
            · simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hkw
              obtain ⟨hwlt, hwrep, hwsc⟩ := hs.nodeOfSound k w hkw
              exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe, (hext0.repEq w hwlt).trans hwrep,
                     (hext0.scopeEq w hwlt).trans hwsc⟩
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hkw
            obtain ⟨hwlt, hwrep, hwsc⟩ := hs.nodeOfSound k w hkw
            exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe, (hext0.repEq w hwlt).trans hwrep,
                   (hext0.scopeEq w hwlt).trans hwsc⟩
        scopedNodesSound := by
          intro k sc w hkw
          subst hst0
          by_cases hemp : scope.isEmpty = true
          · simp only [hemp, ↓reduceIte] at hkw
            obtain ⟨hwlt, hwrep, hwsc⟩ := hs.scopedNodesSound k sc w hkw
            exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe, (hext0.repEq w hwlt).trans hwrep,
                   (hext0.scopeEq w hwlt).trans hwsc⟩
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hkw
            rw [Std.HashMap.getElem?_insert] at hkw
            by_cases hfk : ((f, scope) == (k, sc)) = true
            · simp only [hfk, ↓reduceIte, Option.some.injEq] at hkw
              subst hkw
              have hpeq : (f, scope) = (k, sc) := beq_iff_eq.mp hfk
              cases hpeq
              exact ⟨by rw [hsz0]; omega, hrepV, hscV⟩
            · simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hkw
              obtain ⟨hwlt, hwrep, hwsc⟩ := hs.scopedNodesSound k sc w hkw
              exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe, (hext0.repEq w hwlt).trans hwrep,
                     (hext0.scopeEq w hwlt).trans hwsc⟩
        labelsSound := by
          intro u hu j hj x hx
          by_cases huv : u = v
          · subst huv; rw [hlabEq0, show v = st.labels.size from hs.labelsSize.symm, array_getD_push_self] at hj; simp at hj
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hext0.labelsEq u hult] at hj
            exact hs.labelsSound u hult j hj x ((hext0.nodePremise_iff hult x).mp hx)
        labelListSub := by
          intro u hu j hj
          by_cases huv : u = v
          · subst huv; rw [hllEq0, show v = st.labelList.size from hs.labelListSize.symm, array_getD_push_self] at hj; simp at hj
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hext0.labelListEq u hult] at hj; rw [hext0.labelsEq u hult]
            exact hs.labelListSub u hult j hj
        clashedSound := by
          intro u hu hcl x hx
          by_cases huv : u = v
          · subst huv; rw [hclEq0, show v = st.clashed.size from hs.clashedSize.symm, array_getD_push_self] at hcl; cases hcl
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hclEq0, array_getD_push_lt _ _ _ (hs.clashedSize ▸ hult)] at hcl
            exact hs.clashedSound u hult hcl x ((hext0.nodePremise_iff hult x).mp hx)
        loopsSound := by
          intro u hu r hr x hx
          by_cases huv : u = v
          · subst huv; rw [hloopsEq0, show v = st.loops.size from hs.loopsSize.symm, array_getD_push_self] at hr; simp at hr
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hext0.loopsEq u hult] at hr
            exact hs.loopsSound u hult r hr x ((hext0.nodePremise_iff hult x).mp hx)
        universalsSound := by
          intro u hu rg hrg x hx
          by_cases huv : u = v
          · subst huv; rw [hunivEq0, show v = st.universals.size from hs.universalsSize.symm, array_getD_push_self] at hrg; simp at hrg
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hext0.universalsEq u hult] at hrg
            exact hs.universalsSound u hult rg hrg x ((hext0.nodePremise_iff hult x).mp hx)
        functionalSound := by
          intro u hu rd hrd x hx
          by_cases huv : u = v
          · subst huv; rw [hfuncEq0, show v = st.functional.size from hs.functionalSize.symm, array_getD_push_self] at hrd; simp at hrd
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hext0.functionalEq u hult] at hrd
            exact hs.functionalSound u hult rd hrd x ((hext0.nodePremise_iff hult x).mp hx)
        outCountSound := by
          intro u hu e he
          by_cases huv : u = v
          · subst huv; rw [houtEq0, show v = st.out.size from hs.outSize.symm, array_getD_push_self] at he; simp at he
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hext0.outEq u hult] at he ⊢
            obtain ⟨htlt, hglt, hcnt⟩ := hs.outCountSound u hult e he
            exact ⟨Nat.lt_of_lt_of_le htlt hext0.sizeLe, hglt,
              fun x hx => hcnt x ((hext0.nodePremise_iff hult x).mp hx)⟩
        outGroupSound := by
          intro u hu g hg x hx
          by_cases huv : u = v
          · subst huv; obtain ⟨e, he, _⟩ := hg
            rw [houtEq0, show v = st.out.size from hs.outSize.symm, array_getD_push_self] at he; simp at he
          · have hult : u < st.rep.size := by rw [hsz0] at hu; omega
            rw [hext0.outEq u hult] at hg ⊢
            obtain ⟨y, hy⟩ := hs.outGroupSound u hult g hg x ((hext0.nodePremise_iff hult x).mp hx)
            refine ⟨y, fun e he hge => ?_⟩
            obtain ⟨htlt, _, _⟩ := hs.outCountSound u hult e he
            obtain ⟨hr, hf, hnp⟩ := hy e he hge
            exact ⟨hr, hf, (hext0.nodePremise_iff htlt y).mpr hnp⟩
        innSound := by
          intro w hw rv hrv
          by_cases hwv : w = v
          · subst hwv; rw [hinnEq0, show v = st.inn.size from hs.innSize.symm, array_getD_push_self] at hrv; simp at hrv
          · have hwlt : w < st.rep.size := by rw [hsz0] at hw; omega
            rw [hinnEq0, array_getD_push_lt _ _ _ (hs.innSize ▸ hwlt)] at hrv
            obtain ⟨hult, hinn⟩ := hs.innSound w hwlt rv hrv
            refine ⟨Nat.lt_of_lt_of_le hult hext0.sizeLe, fun x hx => ?_⟩
            obtain ⟨y, hr, hnp⟩ := hinn x ((hext0.nodePremise_iff hult x).mp hx)
            exact ⟨y, hr, (hext0.nodePremise_iff hwlt y).mpr hnp⟩
        nominalWatchSound := by
          intro w u hu
          rw [hnwEq0] at hu
          have hu' : u ∈ (st.nominalWatch.getD w #[]).toList := by
            by_cases hw : w < st.nominalWatch.size
            · rwa [array_getD_push_lt _ _ _ hw] at hu
            · by_cases hweq : w = st.nominalWatch.size
              · subst hweq; rw [array_getD_push_self] at hu; simp at hu
              · have hge : (st.nominalWatch.push #[]).size ≤ w := by simp; omega
                simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge] at hu
          obtain ⟨hwlt, hult, himp⟩ := hs.nominalWatchSound w u hu'
          exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe, Nat.lt_of_lt_of_le hult hext0.sizeLe,
            fun x hx => (hext0.nodePremise_iff hwlt x).mpr (himp x ((hext0.nodePremise_iff hult x).mp hx))⟩
        disjWatchSound := by
          intro w u d hud
          rw [hdwEq0] at hud
          have hud' : (u, d) ∈ (st.disjWatch.getD w #[]).toList := by
            by_cases hw : w < st.disjWatch.size
            · rwa [array_getD_push_lt _ _ _ hw] at hud
            · by_cases hweq : w = st.disjWatch.size
              · subst hweq; rw [array_getD_push_self] at hud; simp at hud
              · have hge : (st.disjWatch.push #[]).size ≤ w := by simp; omega
                simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge] at hud
          obtain ⟨hwlt, hult, hdH, hdisj⟩ := hs.disjWatchSound w u d hud'
          refine ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe, Nat.lt_of_lt_of_le hult hext0.sizeLe,
            fun x hx => hdH x ((hext0.nodePremise_iff hult x).mp hx), fun l r hlr => ?_⟩
          rcases hdisj l r hlr with h1 | h2
          · exact .inl (hnodeOfMono l w h1)
          · exact .inr (hnodeOfMono r w h2)
        queueSound := by
          rw [hqEq0]
          exact workQueue_push_sound
            (P := fun u lbl => u < st0.rep.size ∧ ∀ x, nodePremise c i st0.rep scopeOf' u x → holds i x (c.concept lbl))
            hs.queueSound.1
            (fun k hk => by
              obtain ⟨hult, hq⟩ := hs.queueSound.2 k hk
              exact ⟨Nat.lt_of_lt_of_le hult hext0.sizeLe,
                fun x hx => hq x ((hext0.nodePremise_iff hult x).mp hx)⟩)
            ⟨by rw [hsz0]; omega, fun x hx => by simpa [nodePremise, hrepV] using hx.1⟩
        pathFactsSound := by
          intro w k hmem
          rw [hpfEq0] at hmem
          have hmem' : k ∈ st.pathFacts.getD w {} := by
            by_cases hw : w < st.pathFacts.size
            · rwa [array_getD_push_lt _ _ _ hw] at hmem
            · by_cases hweq : w = st.pathFacts.size
              · subst hweq; rw [array_getD_push_self] at hmem; simp at hmem
              · have hge : (st.pathFacts.push {}).size ≤ w := by simp; omega
                simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge] at hmem
          obtain ⟨hwlt, hpf⟩ := hs.pathFactsSound w k hmem'
          exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe,
            fun x hx => hpf x ((hext0.nodePremise_iff hwlt x).mp hx)⟩
        pathQueueSound := by
          rw [hpqEq0]
          refine ⟨hs.pathQueueSound.1, hs.pathQueueSound.2.1, fun k hk => ?_⟩
          obtain ⟨hwlt, hpq⟩ := hs.pathQueueSound.2.2 k hk
          exact ⟨Nat.lt_of_lt_of_le hwlt hext0.sizeLe,
            fun x hx => hpq x ((hext0.nodePremise_iff hwlt x).mp hx)⟩
      }
    -- Helper: pushing a valid queue item preserves StateSoundWith and ExtendsState
    let Pst (s : State) : Prop :=
      StateSoundWith c i spec s scopeOf' ∧ ExtendsState st s scopeOf scopeOf' ∧
      v < s.rep.size ∧ s.rep.getD v 0 = f ∧ scopeOf' v = scope.toList
    have hpushQ : ∀ (s : State) (lbl : Nat), Pst s →
        (∀ x, nodePremise c i s.rep scopeOf' v x → holds i x (c.concept lbl)) →
        Pst { s with queue := s.queue.push v lbl } := by
      intro s lbl ⟨hsS, hextS, hvlt, hvrep, hvsc⟩ hlbl
      refine ⟨{ hsS with queueSound := (workQueue_push_sound
          (P := fun u l => u < s.rep.size ∧ ∀ x, nodePremise c i s.rep scopeOf' u x → holds i x (c.concept l))
          hsS.queueSound.1 hsS.queueSound.2 ⟨hvlt, hlbl⟩) },
        ⟨hextS.sizeLe, hextS.repEq, hextS.scopeEq, hextS.nodeOfMono,
         hextS.labelsEq, hextS.labelListEq, hextS.outEq,
         hextS.universalsEq, hextS.functionalEq, hextS.loopsEq⟩, hvlt, hvrep, hvsc⟩
    -- Now step through the two queue loops in ensureWitness
    by_cases hemp : scope.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have h0 := hbase _ rfl
      simp only [hemp, ↓reduceIte] at h0
      refine id_bind_inv Pst (fun (res : Nat × State) =>
        StateSoundWith c i spec res.2 scopeOf' ∧ ExtendsState st res.2 scopeOf scopeOf' ∧
        res.1 < res.2.rep.size ∧ res.2.rep.getD res.1 0 = f ∧ scopeOf' res.1 = scope.toList) ?_ ?_
      · apply forIn_array_inv (P := Pst) h0
        intro tp htp s hsS
        simp only [Id.run_pure]
        exact hpushQ s tp hsS (fun x _ => hinit tp htp x)
      · intro s1 hs1
        refine id_bind_inv Pst (fun (res : Nat × State) =>
          StateSoundWith c i spec res.2 scopeOf' ∧ ExtendsState st res.2 scopeOf scopeOf' ∧
          res.1 < res.2.rep.size ∧ res.2.rep.getD res.1 0 = f ∧ scopeOf' res.1 = scope.toList) ?_ ?_
        · apply forIn_array_inv (P := Pst) hs1
          intro g hg s hsS
          simp only [Id.run_pure]
          exact hpushQ s g hsS (fun x hx => hx.2 g (hsS.2.2.2.2 ▸ hg))
        · intro s2 hs2; simp only [Id.run_pure]; exact hs2
    · have hempf : scope.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hempf, Bool.false_eq_true, ↓reduceIte]
      have h0 := hbase _ rfl
      simp only [hempf, Bool.false_eq_true, ↓reduceIte] at h0
      refine id_bind_inv Pst (fun (res : Nat × State) =>
        StateSoundWith c i spec res.2 scopeOf' ∧ ExtendsState st res.2 scopeOf scopeOf' ∧
        res.1 < res.2.rep.size ∧ res.2.rep.getD res.1 0 = f ∧ scopeOf' res.1 = scope.toList) ?_ ?_
      · apply forIn_array_inv (P := Pst) h0
        intro tp htp s hsS
        simp only [Id.run_pure]
        exact hpushQ s tp hsS (fun x _ => hinit tp htp x)
      · intro s1 hs1
        refine id_bind_inv Pst (fun (res : Nat × State) =>
          StateSoundWith c i spec res.2 scopeOf' ∧ ExtendsState st res.2 scopeOf scopeOf' ∧
          res.1 < res.2.rep.size ∧ res.2.rep.getD res.1 0 = f ∧ scopeOf' res.1 = scope.toList) ?_ ?_
        · apply forIn_array_inv (P := Pst) hs1
          intro g hg s hsS
          simp only [Id.run_pure]
          exact hpushQ s g hsS (fun x hx => hx.2 g (hsS.2.2.2.2 ▸ hg))
        · intro s2 hs2; simp only [Id.run_pure]; exact hs2

theorem addPathFact_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v q query : Nat}
    (hv : v < st.rep.size)
    (hfact : ∀ x, nodePremise c i st.rep scopeOf v x → ∃ y, spec.rel q x y ∧ spec.queryPred query y) :
    StateSoundWith c i spec (st.addPathFact v q query) scopeOf ∧
    (st.addPathFact v q query).rep = st.rep ∧
    (st.addPathFact v q query).nodeOf = st.nodeOf ∧
    (st.addPathFact v q query).labels = st.labels ∧
    (st.addPathFact v q query).labelList = st.labelList ∧
    (st.addPathFact v q query).out = st.out ∧
    (st.addPathFact v q query).inn = st.inn ∧
    (st.addPathFact v q query).loops = st.loops ∧
    (st.addPathFact v q query).universals = st.universals ∧
    (st.addPathFact v q query).functional = st.functional := by
  unfold State.addPathFact
  by_cases hge : query ≥ pathKeyStride
  · simp only [hge, ↓reduceIte]
    exact ⟨hs, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · simp only [hge, ↓reduceIte]
    have hflt : query < pathKeyStride := Nat.lt_of_not_le hge
    by_cases hc : (st.pathFacts.getD v {}).contains (packPathKey q query) = true
    · simp only [hc, ↓reduceIte]
      exact ⟨hs, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    · have hcf : (st.pathFacts.getD v {}).contains (packPathKey q query) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨{ hs with pathFactsSound := ?_, pathQueueSound := ?_ },
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      · intro w k hmem
        rcases mem_getD_modify_insert_set st.pathFacts v w (packPathKey q query) k hmem with h0 | ⟨rfl, heq, _⟩
        · exact hs.pathFactsSound w k h0
        · have hk : packPathKey q query = k := beq_iff_eq.mp heq
          subst hk
          rw [unpackPathQ_packPathKey hflt, unpackPathF_packPathKey hflt]
          exact ⟨hv, hfact⟩
      · exact pathQueue_push_sound
          (P := fun u s f => u < st.rep.size ∧
            ∀ x, nodePremise c i st.rep scopeOf u x → ∃ y, spec.rel s x y ∧ spec.queryPred f y)
          hs.pathQueueSound.1 hs.pathQueueSound.2.1 hs.pathQueueSound.2.2 ⟨hv, hfact⟩

theorem pushPathOrConclude_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {u state query : Nat}
    (hu : u < st.rep.size)
    (hfact : ∀ x, nodePremise c i st.rep scopeOf u x → ∃ y, spec.rel state x y ∧ spec.queryPred query y) :
    StateSoundWith c i spec (paths.pushPathOrConclude st u state query) scopeOf ∧
    (paths.pushPathOrConclude st u state query).rep = st.rep ∧
    (paths.pushPathOrConclude st u state query).nodeOf = st.nodeOf ∧
    (paths.pushPathOrConclude st u state query).labels = st.labels ∧
    (paths.pushPathOrConclude st u state query).labelList = st.labelList ∧
    (paths.pushPathOrConclude st u state query).out = st.out ∧
    (paths.pushPathOrConclude st u state query).inn = st.inn ∧
    (paths.pushPathOrConclude st u state query).loops = st.loops ∧
    (paths.pushPathOrConclude st u state query).universals = st.universals ∧
    (paths.pushPathOrConclude st u state query).functional = st.functional := by
  unfold PathConsequences.pushPathOrConclude
  by_cases hcsb : paths.canStepBack.getD state false = true
  · simp only [hcsb, ↓reduceIte]
    exact addPathFact_sound c i spec hs hu hfact
  · have hcsbf : paths.canStepBack.getD state false = false := Bool.eq_false_iff.mpr hcsb
    simp only [hcsbf, Bool.false_eq_true, ↓reduceIte]
    by_cases hemp : ((paths.conclByState.getD state {}).getD query #[]).isEmpty = true
    · simp only [hemp, ↓reduceIte]
      exact ⟨hs, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    · have hempf : ((paths.conclByState.getD state {}).getD query #[]).isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hempf, Bool.false_eq_true, ↓reduceIte]
      let Pwq (wq : WorkQueue) : Prop :=
        wq.nodes.size = wq.labels.size ∧
        ∀ k, k < wq.nodes.size →
          wq.nodes[k]! < st.rep.size ∧
          (∀ x, nodePremise c i st.rep scopeOf wq.nodes[k]! x → holds i x (c.concept wq.labels[k]!))
      have hwq : Pwq (((paths.conclByState.getD state {}).getD query #[]).foldl (init := st.queue)
          fun wq lbl => if !(st.labels.getD u {}).contains lbl then wq.push u lbl else wq) := by
        apply foldl_array_inv (P := Pwq) hs.queueSound
        intro wq hwq lbl hlbl
        by_cases hc : (!(st.labels.getD u {}).contains lbl) = true
        · simp only [hc, ↓reduceIte]
          exact workQueue_push_sound
            (P := fun w l => w < st.rep.size ∧ ∀ x, nodePremise c i st.rep scopeOf w x → holds i x (c.concept l))
            hwq.1 hwq.2 ⟨hu, fun x hx => by
              obtain ⟨y, hxy, hqy⟩ := hfact x hx
              exact spec.conclByState_sound state query lbl hlbl x y hxy hqy⟩
        · have hcf : (!(st.labels.getD u {}).contains lbl) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact hwq
      exact ⟨{ hs with queueSound := hwq },
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem stepBack_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {u r q query : Nat}
    (hu : u < st.rep.size)
    (hstep : ∀ x, nodePremise c i st.rep scopeOf u x →
      ∃ y z, holdsOriented i (c.role r) x y ∧ spec.rel q y z ∧ spec.queryPred query z) :
    StateSoundWith c i spec (paths.stepBack st u r q query) scopeOf ∧
    (paths.stepBack st u r q query).rep = st.rep ∧
    (paths.stepBack st u r q query).nodeOf = st.nodeOf ∧
    (paths.stepBack st u r q query).labels = st.labels ∧
    (paths.stepBack st u r q query).labelList = st.labelList ∧
    (paths.stepBack st u r q query).out = st.out ∧
    (paths.stepBack st u r q query).inn = st.inn ∧
    (paths.stepBack st u r q query).loops = st.loops ∧
    (paths.stepBack st u r q query).universals = st.universals ∧
    (paths.stepBack st u r q query).functional = st.functional := by
  unfold PathConsequences.stepBack
  cases hget : (paths.revStepByState.getD q {})[r]? with
  | none => exact ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some befores =>
    let P (s : State) : Prop :=
      StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.nodeOf = st.nodeOf ∧
      s.labels = st.labels ∧ s.labelList = st.labelList ∧ s.out = st.out ∧
      s.inn = st.inn ∧ s.loops = st.loops ∧ s.universals = st.universals ∧
      s.functional = st.functional
    apply foldl_array_inv (P := P) ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro s ⟨hsS, hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc⟩ stBefore hmem
    have hadd := pushPathOrConclude_sound c i spec hsS (u := u) (state := stBefore) (query := query) (hrep ▸ hu)
      (fun x hx => by
        obtain ⟨y, z, hxy, hyz, hqz⟩ := hstep x (hrep ▸ hx)
        exact ⟨z, spec.revStepByState_sound q r befores hget stBefore hmem x y z hxy hyz, hqz⟩)
    exact ⟨hadd.1, hadd.2.1.trans hrep, hadd.2.2.1.trans hno, hadd.2.2.2.1.trans hlab,
      hadd.2.2.2.2.1.trans hll, hadd.2.2.2.2.2.1.trans hout, hadd.2.2.2.2.2.2.1.trans hinn,
      hadd.2.2.2.2.2.2.2.1.trans hlo, hadd.2.2.2.2.2.2.2.2.1.trans huniv, hadd.2.2.2.2.2.2.2.2.2.trans hfunc⟩

theorem replay_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {u r v : Nat}
    (hu : u < st.rep.size)
    (hedge : ∀ x, nodePremise c i st.rep scopeOf u x →
      ∃ y, holdsOriented i (c.role r) x y ∧ nodePremise c i st.rep scopeOf v y) :
    StateSoundWith c i spec (paths.replay st u r v) scopeOf ∧
    (paths.replay st u r v).rep = st.rep ∧
    (paths.replay st u r v).nodeOf = st.nodeOf ∧
    (paths.replay st u r v).labels = st.labels ∧
    (paths.replay st u r v).labelList = st.labelList ∧
    (paths.replay st u r v).out = st.out ∧
    (paths.replay st u r v).inn = st.inn ∧
    (paths.replay st u r v).loops = st.loops ∧
    (paths.replay st u r v).universals = st.universals ∧
    (paths.replay st u r v).functional = st.functional := by
  unfold PathConsequences.replay
  dsimp only
  by_cases hqemp : (paths.revStepByRole.getD r {}).isEmpty = true
  · simp only [hqemp, ↓reduceIte]
    exact ⟨hs, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · have hqempf : (paths.revStepByRole.getD r {}).isEmpty = false := Bool.eq_false_iff.mpr hqemp
    simp only [hqempf, Bool.false_eq_true, ↓reduceIte]
    let P (s : State) : Prop :=
      StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.nodeOf = st.nodeOf ∧
      s.labels = st.labels ∧ s.labelList = st.labelList ∧ s.out = st.out ∧
      s.inn = st.inn ∧ s.loops = st.loops ∧ s.universals = st.universals ∧
      s.functional = st.functional
    have hfoldBef : ∀ (s : State) (q query : Nat) (befores : Array Nat),
        P s → (paths.revStepByRole.getD r {})[q]? = some befores →
        (∀ y, nodePremise c i st.rep scopeOf v y → ∃ z, spec.rel q y z ∧ spec.queryPred query z) →
        P (befores.foldl (fun s state => paths.pushPathOrConclude s u state query) s) := by
      intro s q query befores hPs hget hfactV
      apply foldl_array_inv (P := P) hPs
      intro s' ⟨hsS, hrep, hno, hlab, hll, hout, hinn, hlo, huniv, hfunc⟩ stBefore hmem
      have hadd := pushPathOrConclude_sound c i spec hsS (u := u) (state := stBefore) (query := query) (hrep ▸ hu)
        (fun x hx => by
          obtain ⟨y, hxy, hvy⟩ := hedge x (hrep ▸ hx)
          obtain ⟨z, hyz, hqz⟩ := hfactV y hvy
          exact ⟨z, spec.revStepByRole_sound r q befores hget stBefore hmem x y z hxy hyz, hqz⟩)
      exact ⟨hadd.1, hadd.2.1.trans hrep, hadd.2.2.1.trans hno, hadd.2.2.2.1.trans hlab,
        hadd.2.2.2.2.1.trans hll, hadd.2.2.2.2.2.1.trans hout, hadd.2.2.2.2.2.2.1.trans hinn,
        hadd.2.2.2.2.2.2.2.1.trans hlo, hadd.2.2.2.2.2.2.2.2.1.trans huniv, hadd.2.2.2.2.2.2.2.2.2.trans hfunc⟩
    have hst1 : P ((st.pathFacts.getD v {}).fold (init := st) fun s k =>
        match (paths.revStepByRole.getD r {})[unpackPathQ k]? with
        | none => s
        | some befores => befores.foldl (fun s state => paths.pushPathOrConclude s u state (unpackPathF k)) s) := by
      apply fold_hashSet_inv (P := P) ⟨hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      intro s hPs k hk
      cases hget : (paths.revStepByRole.getD r {})[unpackPathQ k]? with
      | none => exact hPs
      | some befores => exact hfoldBef s (unpackPathQ k) (unpackPathF k) befores hPs hget (hs.pathFactsSound v k hk).2
    by_cases hemp : paths.seeds.isEmpty = true
    · simp only [hemp, ↓reduceIte]; exact hst1
    · simp only [hemp]
      apply foldl_array_inv (P := P) hst1
      intro s1 hP1 lbl hlbl
      have hlblMem : lbl ∈ (st.labelList.getD v #[]).toList := hst1.2.2.2.2.1 ▸ hlbl
      have hvlt : v < st.rep.size := Classical.byContradiction fun hge => by
        have hge' : st.labelList.size ≤ v := by rw [hs.labelListSize]; omega
        have hem : st.labelList.getD v #[] = #[] := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge']
        rw [hem] at hlblMem; simp at hlblMem
      have hlblSound := hs.labelsSound v hvlt lbl (hs.labelListSub v hvlt lbl hlblMem)
      apply foldl_array_inv (P := P) hP1
      intro s hPs qq hqq
      cases hget : (paths.revStepByRole.getD r {})[qq.1]? with
      | none => exact hPs
      | some befores =>
        exact hfoldBef s qq.1 qq.2 befores hPs hget (fun y hvy => spec.seeds_sound lbl qq.1 qq.2 hqq y (hlblSound y hvy))

theorem advance_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {v q query : Nat}
    (hv : v < st.rep.size)
    (hfact : ∀ x, nodePremise c i st.rep scopeOf v x → ∃ y, spec.rel q x y ∧ spec.queryPred query y) :
    StateSoundWith c i spec (paths.advance st v q query) scopeOf ∧
    (paths.advance st v q query).rep = st.rep ∧
    (paths.advance st v q query).nodeOf = st.nodeOf := by
  unfold PathConsequences.advance
  dsimp only
  let P (s : State) : Prop :=
    StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.nodeOf = st.nodeOf ∧
    s.inn = st.inn ∧ s.loops = st.loops
  let Q (s : State) : Prop :=
    StateSoundWith c i spec s scopeOf ∧ s.rep = st.rep ∧ s.nodeOf = st.nodeOf
  have hs1 : P (if !((paths.conclByState.getD q {}).getD query #[]).isEmpty then
      let lab := st.labels.getD v {}
      let wq := st.queue
      let st0 := { st with queue := {} }
      let wq' := ((paths.conclByState.getD q {}).getD query #[]).foldl (init := wq) fun wq lbl =>
        if !lab.contains lbl then wq.push v lbl else wq
      { st0 with queue := wq' } else st) := by
    by_cases hemp : (!((paths.conclByState.getD q {}).getD query #[]).isEmpty) = true
    · simp only [hemp, ↓reduceIte]
      let Pwq (wq : WorkQueue) : Prop :=
        wq.nodes.size = wq.labels.size ∧
        ∀ k, k < wq.nodes.size →
          wq.nodes[k]! < st.rep.size ∧
          (∀ x, nodePremise c i st.rep scopeOf wq.nodes[k]! x → holds i x (c.concept wq.labels[k]!))
      have hwq : Pwq (((paths.conclByState.getD q {}).getD query #[]).foldl (init := st.queue)
          fun wq lbl => if !(st.labels.getD v {}).contains lbl then wq.push v lbl else wq) := by
        apply foldl_array_inv (P := Pwq) hs.queueSound
        intro wq hwq lbl hlbl
        by_cases hc : (!(st.labels.getD v {}).contains lbl) = true
        · simp only [hc, ↓reduceIte]
          exact workQueue_push_sound
            (P := fun w l => w < st.rep.size ∧ ∀ x, nodePremise c i st.rep scopeOf w x → holds i x (c.concept l))
            hwq.1 hwq.2 ⟨hv, fun x hx => by
              obtain ⟨y, hxy, hqy⟩ := hfact x hx
              exact spec.conclByState_sound q query lbl hlbl x y hxy hqy⟩
        · have hcf : (!(st.labels.getD v {}).contains lbl) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact hwq
      exact ⟨{ hs with queueSound := hwq }, rfl, rfl, rfl, rfl⟩
    · have hempf : (!((paths.conclByState.getD q {}).getD query #[]).isEmpty) = false := Bool.eq_false_iff.mpr hemp
      simp only [hempf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hs, rfl, rfl, rfl, rfl⟩
  have htail : ∀ (s0 : State), P s0 →
      Q (Id.run do
        if (paths.revStepByState.getD q {}).isEmpty then return s0
        let mut s := s0
        for (r, parent) in s.inn.getD v #[] do
          if let some befores := (paths.revStepByState.getD q {})[r]? then
            s := befores.foldl (fun s state => paths.pushPathOrConclude s parent state query) s
        let lo := s.loops.getD v {}
        if !lo.isEmpty then
          for r in lo do
            if let some befores := (paths.revStepByState.getD q {})[r]? then
              s := befores.foldl (fun s state => paths.pushPathOrConclude s v state query) s
        return s) := by
    intro s0 hs0
    by_cases hremp : (paths.revStepByState.getD q {}).isEmpty = true
    · simp only [hremp, ↓reduceIte, Id.run_pure]
      exact ⟨hs0.1, hs0.2.1, hs0.2.2.1⟩
    · have hrempf : (paths.revStepByState.getD q {}).isEmpty = false := Bool.eq_false_iff.mpr hremp
      simp only [hrempf, Bool.false_eq_true, ↓reduceIte]
      have hfoldBef : ∀ (s : State) (u r : Nat) (befores : Array Nat),
          P s → u < st.rep.size → (paths.revStepByState.getD q {})[r]? = some befores →
          (∀ x, nodePremise c i st.rep scopeOf u x →
            ∃ y, holdsOriented i (c.role r) x y ∧ nodePremise c i st.rep scopeOf v y) →
          P (befores.foldl (fun s state => paths.pushPathOrConclude s u state query) s) := by
        intro s u r befores hPs hu hget hedgeU
        apply foldl_array_inv (P := P) hPs
        intro s' ⟨hsS, hrep, hno, hinn, hlo⟩ stBefore hmem
        have hadd := pushPathOrConclude_sound c i spec hsS (u := u) (state := stBefore) (query := query) (hrep ▸ hu)
          (fun x hx => by
            obtain ⟨y, hxy, hvy⟩ := hedgeU x (hrep ▸ hx)
            obtain ⟨z, hyz, hqz⟩ := hfact y hvy
            exact ⟨z, spec.revStepByState_sound q r befores hget stBefore hmem x y z hxy hyz, hqz⟩)
        exact ⟨hadd.1, hadd.2.1.trans hrep, hadd.2.2.1.trans hno,
          hadd.2.2.2.2.2.2.1.trans hinn, hadd.2.2.2.2.2.2.2.1.trans hlo⟩
      refine id_bind_inv P Q ?_ ?_
      · apply forIn_array_inv (P := P) hs0
        intro rp hrp s hPs
        have hrp0 : rp ∈ (st.inn.getD v #[]).toList := hs0.2.2.2.1 ▸ hrp
        obtain ⟨hplt, hinnS⟩ := hs.innSound v hv rp hrp0
        cases hget : (paths.revStepByState.getD q {})[rp.1]? with
        | none => simp only [Id.run_pure]; exact hPs
        | some befores =>
          simp only [Id.run_pure]
          exact hfoldBef s rp.2 rp.1 befores hPs hplt hget hinnS
      · intro s2 hs2
        by_cases hloE : (!(s2.loops.getD v {}).isEmpty) = true
        · simp only [hloE, ↓reduceIte]
          refine id_bind_inv P Q ?_ ?_
          · apply forIn_hashSet_inv (P := P) hs2
            intro r hr s hPs
            have hr0 : r ∈ st.loops.getD v {} := hs2.2.2.2.2 ▸ hr
            have hloop := hs.loopsSound v hv r hr0
            cases hget : (paths.revStepByState.getD q {})[r]? with
            | none => simp only [Id.run_pure]; exact hPs
            | some befores =>
              simp only [Id.run_pure]
              exact hfoldBef s v r befores hPs hv hget (fun x hx => ⟨x, hloop x hx, hx⟩)
          · intro s3 hs3; simp only [Id.run_pure]; exact ⟨hs3.1, hs3.2.1, hs3.2.2.1⟩
        · have hloEf : (!(s2.loops.getD v {}).isEmpty) = false := Bool.eq_false_iff.mpr hloE
          simp only [hloEf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
          exact ⟨hs2.1, hs2.2.1, hs2.2.2.1⟩
  by_cases hemp : (!((paths.conclByState.getD q {}).getD query #[]).isEmpty) = true
  · simp only [hemp, ↓reduceIte] at hs1 ⊢
    exact htail _ hs1
  · have hempf : (!((paths.conclByState.getD q {}).getD query #[]).isEmpty) = false := Bool.eq_false_iff.mpr hemp
    simp only [hempf, Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
    exact htail _ hs1

theorem scopeFor_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {rsub : RoleSubTable}
    (hrsub : ∀ a b, rsub.sub c.index a b = true → b ∈ (c.index.superRoles.getD a #[]).toList)
    {v r g : Nat}
    (hv : v < st.rep.size) (hg : g ∈ (st.scopeFor c.index rsub v r).toList) :
    ∀ x, nodePremise c i st.rep scopeOf v x →
      ∀ y, holdsOriented i (c.role r) x y → holds i y (c.concept g) := by
  unfold State.scopeFor at hg
  dsimp only at hg
  by_cases hemp : (st.universals.getD v #[]).isEmpty = true
  · simp only [hemp, ↓reduceIte] at hg; simp at hg
  · have hempf : (st.universals.getD v #[]).isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hempf, Bool.false_eq_true, ↓reduceIte] at hg
    let Good (g' : Nat) : Prop :=
      ∀ x, nodePremise c i st.rep scopeOf v x →
        ∀ y, holdsOriented i (c.role r) x y → holds i y (c.concept g')
    let P (acc : Option Nat × Option (Std.HashSet Nat)) : Prop :=
      (∀ g0, acc.1 = some g0 → Good g0) ∧
      (∀ sc, acc.2 = some sc → ∀ g' ∈ sc, Good g')
    let Q (arr : Array Nat) : Prop := g ∈ arr.toList → Good g
    revert hg
    refine id_bind_inv P Q ?_ ?_
    · apply forIn_array_inv (P := P) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      intro sg hsg acc ⟨h1, h2⟩
      by_cases hc : rsub.sub c.index r sg.1 = true
      · simp only [hc, ↓reduceIte]
        have hgoodSg : Good sg.2 := fun x hx y hxy =>
          hs.universalsSound v hv sg hsg x hx y
            (c.index_superRoles_sound i hm (hrsub r sg.1 hc) x y hxy)
        cases hm2 : acc.2 with
        | some sc =>
          simp only [Id.run_pure]
          refine ⟨h1, fun sc' hsc' g' hg' => ?_⟩
          cases hsc'
          rcases Std.HashSet.mem_insert.mp hg' with heq | h0
          · rw [← beq_iff_eq.mp heq]; exact hgoodSg
          · exact h2 sc hm2 g' h0
        | none =>
          cases hm1 : acc.1 with
          | none =>
            simp only [Id.run_pure]
            refine ⟨?_, fun _ h => by cases h⟩
            intro g0 hg0; cases hg0; exact hgoodSg
          | some g0 =>
            by_cases hne : (sg.2 != g0) = true
            · simp only [hne, ↓reduceIte, Id.run_pure]
              refine ⟨fun g1 hg1 => h1 g1 (hm1.trans hg1), fun sc' hsc' g' hg' => ?_⟩
              cases hsc'
              rcases Std.HashSet.mem_insert.mp hg' with heq | h0
              · rw [← beq_iff_eq.mp heq]; exact hgoodSg
              · rcases Std.HashSet.mem_insert.mp h0 with heq0 | hnil
                · rw [← beq_iff_eq.mp heq0]; exact h1 g0 hm1
                · simp at hnil
            · have hnef : (sg.2 != g0) = false := Bool.eq_false_iff.mpr hne
              simp only [hnef, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
              exact ⟨h1, h2⟩
      · have hcf : rsub.sub c.index r sg.1 = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; exact ⟨h1, h2⟩
    · intro acc hall hg'
      cases hm2 : acc.2 with
      | some sc =>
        rw [hm2] at hg'; simp only [Id.run_pure] at hg'
        have hmem : g ∈ sc := Std.HashSet.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp hg')
        exact hall.2 sc hm2 g hmem
      | none =>
        rw [hm2] at hg'
        cases hm1 : acc.1 with
        | some g0 =>
          rw [hm1] at hg'; simp only [Id.run_pure, List.mem_singleton] at hg'
          subst hg'; exact hall.1 g hm1
        | none => rw [hm1] at hg'; simp [Id.run_pure] at hg'

theorem foldl_min_mem (xs : List Nat) (acc : Nat) :
    xs.foldl min acc = acc ∨ xs.foldl min acc ∈ xs := by
  induction xs generalizing acc with
  | nil => exact .inl rfl
  | cons a rest ih =>
    rw [List.foldl_cons]
    rcases ih (min acc a) with h1 | h2
    · by_cases hle : acc ≤ a
      · rw [Nat.min_eq_left hle] at h1 ⊢; exact .inl h1
      · rw [Nat.min_eq_right (Nat.le_of_not_le hle)] at h1 ⊢; exact .inr (by simp [h1])
    · exact .inr (by simp [h2])

theorem array_getD_modify_ne {α : Type} (xs : Array α) (f : α → α) (d : α) {i j : Nat}
    (hne : i ≠ j) : (xs.modify i f).getD j d = xs.getD j d := by
  by_cases hj : j < xs.size
  · have hj' : j < (xs.modify i f).size := by simpa using hj
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj,
      Array.getElem?_eq_getElem hj', Array.getElem_modify_of_ne hne]
  · have hj' : ¬ j < (xs.modify i f).size := by simpa using hj
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hj),
      Array.getElem?_eq_none (Nat.le_of_not_lt hj')]

/-- Local edge-array soundness predicate for node `v` under `(st, scopeOf)`. -/
def EdgesSound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (st : State) (scopeOf : Nat → List Nat) (v : Nat) (edges : Array WitnessEdge) : Prop :=
  (∀ e ∈ edges.toList,
    e.target < st.rep.size ∧ e.group < edges.size ∧
    (∀ x, nodePremise c i st.rep scopeOf v x →
      AtLeast e.count (fun y => holdsOriented i (c.role e.role) x y ∧ holds i y (c.concept e.filler)))) ∧
  (∀ g, (∃ e ∈ edges.toList, e.group = g) →
    ∀ x, nodePremise c i st.rep scopeOf v x →
      ∃ y, ∀ e ∈ edges.toList, e.group = g →
        holdsOriented i (c.role e.role) x y ∧ holds i y (c.concept e.filler) ∧
        nodePremise c i st.rep scopeOf e.target y)

theorem edgesSound_of_extends {c : CoreTBox p} {dm : DatatypeMap} {i : Interpretation dm}
    {st st' : State} {s s' : Nat → List Nat} (hext : ExtendsState st st' s s')
    {v : Nat} (hv : v < st.rep.size) {edges : Array WitnessEdge}
    (he : EdgesSound c i st s v edges) : EdgesSound c i st' s' v edges := by
  refine ⟨?_, ?_⟩
  · intro e hmem
    obtain ⟨htlt, hglt, hcnt⟩ := he.1 e hmem
    exact ⟨Nat.lt_of_lt_of_le htlt hext.sizeLe, hglt,
      fun x hx => hcnt x ((hext.nodePremise_iff hv x).mp hx)⟩
  · intro g hg x hx
    obtain ⟨y, hy⟩ := he.2 g hg x ((hext.nodePremise_iff hv x).mp hx)
    refine ⟨y, fun e hmem hge => ?_⟩
    obtain ⟨htlt, _, _⟩ := he.1 e hmem
    obtain ⟨hr, hf, hnp⟩ := hy e hmem hge
    exact ⟨hr, hf, (hext.nodePremise_iff htlt y).mpr hnp⟩

theorem mergeFunctional_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {rsub : RoleSubTable}
    (hrsub : ∀ a b, rsub.sub c.index a b = true → b ∈ (c.index.superRoles.getD a #[]).toList)
    {v : Nat} (hv : v < st.rep.size) :
    let edges := st.mergeFunctional c.index rsub v
    edges.size = (st.out.getD v #[]).size ∧ EdgesSound c i st scopeOf v edges := by
  unfold State.mergeFunctional
  dsimp only
  let P (edges : Array WitnessEdge) : Prop :=
    edges.size = (st.out.getD v #[]).size ∧ EdgesSound c i st scopeOf v edges
  have hinit : P (st.out.getD v #[]) :=
    ⟨rfl, hs.outCountSound v hv, hs.outGroupSound v hv⟩
  apply id_bind_inv P P
  · apply forIn_array_inv (P := P) hinit
    intro rd hrd edges ⟨hsz, hcnt, hgrp⟩
    let groups : Std.HashSet Nat := edges.foldl (init := {}) fun acc edge =>
      if edge.count == 1 && rsub.sub c.index edge.role rd.1 &&
          (st.labels.getD edge.target {}).contains rd.2 then acc.insert edge.group else acc
    have hgroupsSpec : ∀ g ∈ groups, ∃ e ∈ edges.toList,
        e.group = g ∧ e.count = 1 ∧
        rsub.sub c.index e.role rd.1 = true ∧
        (st.labels.getD e.target {}).contains rd.2 = true := by
      let Pg (acc : Std.HashSet Nat) : Prop :=
        ∀ g ∈ acc, ∃ e ∈ edges.toList, e.group = g ∧ e.count = 1 ∧
          rsub.sub c.index e.role rd.1 = true ∧
          (st.labels.getD e.target {}).contains rd.2 = true
      apply foldl_array_inv (P := Pg)
      · intro _ h; simp at h
      · intro acc hacc edge hedge
        by_cases hcond : (edge.count == 1 && rsub.sub c.index edge.role rd.1 &&
            (st.labels.getD edge.target {}).contains rd.2) = true
        · simp only [hcond, ↓reduceIte]
          intro g hg
          rcases Std.HashSet.mem_insert.mp hg with heq | h0
          · have hge : edge.group = g := beq_iff_eq.mp heq
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact ⟨edge, hedge, hge, hcond.1.1, hcond.1.2, hcond.2⟩
          · exact hacc g h0
        · have hcf : (edge.count == 1 && rsub.sub c.index edge.role rd.1 &&
              (st.labels.getD edge.target {}).contains rd.2) = false := Bool.eq_false_iff.mpr hcond
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact hacc
    split
    · rename_i hgtRaw
      have hgt : groups.size > 1 := hgtRaw
      simp only [Id.run_pure]
      let gMin := groups.toArray.foldl min edges.size
      have hgMinLt : gMin < edges.size := by
        have hne : groups.toArray.toList ≠ [] := by
          intro hempty
          have hlen : groups.toList.length = 0 := by
            have := congrArg List.length hempty
            simpa [Std.HashSet.toList_toArray] using this
          have hszg : groups.size = 0 := by rw [← Std.HashSet.length_toList]; exact hlen
          omega
        cases hlst : groups.toArray.toList with
        | nil => exact absurd hlst hne
        | cons g0 tl =>
          have hg0Mem : g0 ∈ groups := by
            have : g0 ∈ groups.toArray.toList := by rw [hlst]; simp
            exact Std.HashSet.mem_toList.mp (by simpa [Std.HashSet.toList_toArray] using this)
          obtain ⟨e0, he0, he0g, _, _, _⟩ := hgroupsSpec g0 hg0Mem
          have hg0Lt : g0 < edges.size := he0g ▸ (hcnt e0 he0).2.1
          have hfoldLe : ∀ (xs : List Nat) (acc : Nat), xs.foldl min acc ≤ acc := by
            intro xs; induction xs with
            | nil => intro acc; exact Nat.le_refl _
            | cons a rest ih => intro acc; exact Nat.le_trans (ih _) (Nat.min_le_left _ _)
          have : gMin ≤ min edges.size g0 := by
            dsimp only [gMin]; rw [← Array.foldl_toList, hlst, List.foldl_cons]
            exact hfoldLe tl _
          have : min edges.size g0 ≤ g0 := Nat.min_le_right _ _
          omega
      change P (edges.map fun edge => if groups.contains edge.group then { edge with group := gMin } else edge)
      refine ⟨by simp [hsz], ?_, ?_⟩
      · intro e' he'
        have he'm : e' ∈ edges.toList.map (fun edge => if groups.contains edge.group then { edge with group := gMin } else edge) := by
          simpa [Array.toList_map] using he'
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'm
        obtain ⟨htlt, hglt, hce⟩ := hcnt e he
        by_cases hc : groups.contains e.group = true
        · simp only [hc, ↓reduceIte, Array.size_map]; exact ⟨htlt, hgMinLt, hce⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Array.size_map]; exact ⟨htlt, hglt, hce⟩
      · intro g ⟨e', he', he'g⟩ x hx
        have he'm : e' ∈ edges.toList.map (fun edge => if groups.contains edge.group then { edge with group := gMin } else edge) := by
          simpa [Array.toList_map] using he'
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he'm
        by_cases hmerge : g = gMin
        · have hne : groups.toList ≠ [] := by
            intro hempty
            have hszg : groups.size = 0 := by rw [← Std.HashSet.length_toList, hempty]; rfl
            omega
          cases hglst : groups.toList with
          | nil => exact absurd hglst hne
          | cons g1 _ =>
            have hg1Mem : g1 ∈ groups := Std.HashSet.mem_toList.mp (by rw [hglst]; simp)
            obtain ⟨e1, he1, he1g, _, hr1, hd1⟩ := hgroupsSpec g1 hg1Mem
            obtain ⟨y1, hy1⟩ := hgrp g1 ⟨e1, he1, he1g⟩ x hx
            have hbound : holds i x (.max 1 (c.role rd.1) (c.concept rd.2)) :=
              hs.functionalSound v hv rd hrd x hx
            have hy1Qual : holdsOriented i (c.role rd.1) x y1 ∧ holds i y1 (c.concept rd.2) := by
              obtain ⟨hr, _, hnp⟩ := hy1 e1 he1 he1g
              have ht1 : e1.target < st.rep.size := (hcnt e1 he1).1
              exact ⟨c.index_superRoles_sound i hm (hrsub _ _ hr1) x y1 hr,
                hs.labelsSound e1.target ht1 rd.2 (Std.HashSet.contains_iff_mem.mp hd1) y1 hnp⟩
            have hgMinMem : gMin ∈ groups := by
              have hmem := foldl_min_mem groups.toArray.toList edges.size
              rw [Array.foldl_toList] at hmem
              rcases hmem with heq | hlstMem
              · exact absurd heq (Nat.ne_of_lt hgMinLt)
              · exact Std.HashSet.mem_toList.mp (by rw [← Std.HashSet.toList_toArray]; exact hlstMem)
            refine ⟨y1, fun e2 he2 he2g => ?_⟩
            have he2m : e2 ∈ edges.toList.map (fun edge => if groups.contains edge.group then { edge with group := gMin } else edge) := by
              simpa [Array.toList_map] using he2
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp he2m
            by_cases hc2 : groups.contains e.group = true
            · simp only [hc2, ↓reduceIte] at he2g ⊢
              have hgMem : e.group ∈ groups := Std.HashSet.contains_iff_mem.mp hc2
              obtain ⟨eg, heg, hegg, _, hrg, hdg⟩ := hgroupsSpec e.group hgMem
              obtain ⟨yg, hyg⟩ := hgrp e.group ⟨eg, heg, hegg⟩ x hx
              have hygQual : holdsOriented i (c.role rd.1) x yg ∧ holds i yg (c.concept rd.2) := by
                obtain ⟨hr, _, hnp⟩ := hyg eg heg hegg
                have htg : eg.target < st.rep.size := (hcnt eg heg).1
                exact ⟨c.index_superRoles_sound i hm (hrsub _ _ hrg) x yg hr,
                  hs.labelsSound eg.target htg rd.2 (Std.HashSet.contains_iff_mem.mp hdg) yg hnp⟩
              have heqY : yg = y1 := functionalWitness_eq hbound hygQual hy1Qual
              rw [← heqY]
              exact hyg e he rfl
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at he2g ⊢
              rw [hmerge] at he2g
              rw [← he2g] at hgMinMem
              exact absurd (Std.HashSet.contains_iff_mem.mpr hgMinMem) hc2
        · have he0Not : groups.contains e0.group = false := by
            by_cases hc0 : groups.contains e0.group = true
            · simp only [hc0, ↓reduceIte] at he'g; exact absurd he'g.symm hmerge
            · exact Bool.eq_false_iff.mpr hc0
          simp only [he0Not, Bool.false_eq_true, ↓reduceIte] at he'g
          obtain ⟨y, hy⟩ := hgrp g ⟨e0, he0, he'g⟩ x hx
          refine ⟨y, fun e2 he2 he2g => ?_⟩
          have he2m : e2 ∈ edges.toList.map (fun edge => if groups.contains edge.group then { edge with group := gMin } else edge) := by
            simpa [Array.toList_map] using he2
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp he2m
          by_cases hc2 : groups.contains e.group = true
          · simp only [hc2, ↓reduceIte] at he2g; exact absurd he2g.symm hmerge
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at he2g ⊢
            exact hy e he he2g
    · simp only [Id.run_pure]; exact ⟨hsz, hcnt, hgrp⟩
  · intro edges hedges; simp only [Id.run_pure]; exact hedges

theorem refineEdges_sound (c : CoreTBox p) {dm : DatatypeMap} (i : Interpretation dm)
    (hm : p.Models i) {paths : PathConsequences} (spec : PathSpec paths c i)
    {st : State} {scopeOf : Nat → List Nat}
    (hs : StateSoundWith c i spec st scopeOf) {rsub : RoleSubTable}
    (hrsub : ∀ a b, rsub.sub c.index a b = true → b ∈ (c.index.superRoles.getD a #[]).toList)
    {v : Nat} (hv : v < st.rep.size)
    (initial : Array Nat) (hinit : ∀ tp ∈ initial.toList, ∀ x, holds i x (c.concept tp)) :
    let res := st.refineEdges c.index rsub v initial
    ∃ scopeOf',
      StateSoundWith c i spec res.1 scopeOf' ∧
      ExtendsState st res.1 scopeOf scopeOf' ∧
      res.2.size = (st.out.getD v #[]).size ∧
      EdgesSound c i res.1 scopeOf' v res.2 := by
  unfold State.refineEdges
  dsimp only
  let Q (res : State × Array WitnessEdge) : Prop :=
    ∃ scopeOf',
      StateSoundWith c i spec res.1 scopeOf' ∧
      ExtendsState st res.1 scopeOf scopeOf' ∧
      res.2.size = (st.out.getD v #[]).size ∧
      EdgesSound c i res.1 scopeOf' v res.2
  by_cases hemp : (st.functional.getD v #[]).isEmpty = true
  · simp only [hemp, ↓reduceIte]
    let P1 (se : State × Array WitnessEdge) : Prop :=
      ∃ scopeOf',
        StateSoundWith c i spec se.1 scopeOf' ∧
        ExtendsState st se.1 scopeOf scopeOf' ∧
        se.2.size = (st.out.getD v #[]).size ∧
        EdgesSound c i se.1 scopeOf' v se.2
    refine id_bind_inv P1 Q ?_ ?_
    · apply forIn_range_inv (P := P1)
      · exact ⟨scopeOf, hs, ExtendsState.refl st scopeOf, rfl, hs.outCountSound v hv, hs.outGroupSound v hv⟩
      · intro idx _ hidxLt ⟨s, edges⟩ ⟨sc, hsS, hext, hsz, hcnt, hgrp⟩
        have hidxLt' : idx < edges.size := by rw [hsz]; exact hidxLt
        have hedgeMem : edges[idx]! ∈ edges.toList := by
          rw [getElem!_pos edges idx hidxLt']; exact Array.getElem_mem_toList hidxLt'
        let edge := edges[idx]!
        let scope := s.scopeFor c.index rsub v edge.role
        split
        · simp only [Id.run_pure]
          exact ⟨sc, hsS, hext, hsz, hcnt, hgrp⟩
        · simp only [Id.run_pure]
          obtain ⟨sc', hs', hext', htlt, htrep, htsc⟩ :=
            ensureWitness_sound c i spec hsS edge.filler scope initial hinit
          let target := (s.ensureWitness edge.filler scope initial).1
          let next := (s.ensureWitness edge.filler scope initial).2
          have hv' : v < s.rep.size := Nat.lt_of_lt_of_le hv hext.sizeLe
          have hedges' := edgesSound_of_extends hext' hv' ⟨hcnt, hgrp⟩
          refine ⟨sc', hs', hext.trans hext', by simp [hsz], ?_, ?_⟩
          · intro e' he'
            change e' ∈ (edges.set! idx { edge with target }).toList at he'
            obtain ⟨k, hklt, rfl⟩ := List.mem_iff_getElem.mp he'
            have hklt' : k < edges.size := by simpa [Array.length_toList] using hklt
            have hkset : k < (edges.set! idx { edge with target }).size := by simpa using hklt'
            have hgetK : (edges.set! idx { edge with target }).toList[k] =
                if idx = k then { edge with target } else edges[k] := by
              rw [Array.getElem_toList]
              simp only [Array.set!, Array.setIfInBounds, hidxLt', ↓reduceDIte, Array.getElem_set]
            dsimp only
            rw [hgetK]
            by_cases hik : idx = k
            · subst hik
              simp only [↓reduceIte]
              obtain ⟨_, hglt, hce⟩ := hedges'.1 edge hedgeMem
              exact ⟨htlt, by simpa using hglt, hce⟩
            · simp only [hik, ↓reduceIte]
              have hmemk : edges[k] ∈ edges.toList := Array.getElem_mem_toList hklt'
              obtain ⟨htk, hgk, hck⟩ := hedges'.1 edges[k] hmemk
              exact ⟨htk, by simpa using hgk, hck⟩
          · intro g ⟨e', he', he'g⟩ x hx
            change e' ∈ (edges.set! idx { edge with target }).toList at he'
            obtain ⟨k, hklt, rfl⟩ := List.mem_iff_getElem.mp he'
            have hklt' : k < edges.size := by simpa [Array.length_toList] using hklt
            have hgetK : (edges.set! idx { edge with target }).toList[k] =
                if idx = k then { edge with target } else edges[k] := by
              rw [Array.getElem_toList]
              simp only [Array.set!, Array.setIfInBounds, hidxLt', ↓reduceDIte, Array.getElem_set]
            have hgk_eq : edges[k].group = g := by
              rw [hgetK] at he'g
              by_cases hik : idx = k
              · subst hik; simp only [↓reduceIte] at he'g
                simpa [edge, getElem!_pos edges idx hidxLt'] using he'g
              · simp only [hik, ↓reduceIte] at he'g; exact he'g
            obtain ⟨y, hy⟩ := hedges'.2 g ⟨edges[k], Array.getElem_mem_toList hklt', hgk_eq⟩ x hx
            refine ⟨y, fun e2 he2 he2g => ?_⟩
            change e2 ∈ (edges.set! idx { edge with target }).toList at he2
            obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp he2
            have hjlt' : j < edges.size := by simpa [Array.length_toList] using hjlt
            have hgetJ : (edges.set! idx { edge with target }).toList[j] =
                if idx = j then { edge with target } else edges[j] := by
              rw [Array.getElem_toList]
              simp only [Array.set!, Array.setIfInBounds, hidxLt', ↓reduceDIte, Array.getElem_set]
            rw [hgetJ] at he2g ⊢
            by_cases hij : idx = j
            · subst hij
              simp only [↓reduceIte] at he2g ⊢
              obtain ⟨hr, hf, _⟩ := hy edge hedgeMem he2g
              refine ⟨hr, hf, ?_⟩
              refine ⟨by change holds i y (c.concept (next.rep.getD target 0)); rw [htrep]; exact hf, fun gf hgf => ?_⟩
              rw [htsc] at hgf
              have hscS := scopeFor_sound c i hm spec hsS hrsub hv' hgf
              exact hscS x ((hext'.nodePremise_iff hv' x).mp hx) y hr
            · simp only [hij, ↓reduceIte] at he2g ⊢
              exact hy edges[j] (Array.getElem_mem_toList hjlt') he2g
    · intro se hse; simp only [Id.run_pure]; exact hse
  · have hempf : (st.functional.getD v #[]).isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hempf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hmergeSz, hmergeSound⟩ := mergeFunctional_sound c i hm spec hs hrsub hv
    let edges0 := st.mergeFunctional c.index rsub v
    let Pgrp (groups : Std.HashMap Nat (Array Nat)) : Prop :=
      ∀ kv ∈ groups.toList, kv.2.size > 0 ∧
        ∀ idx ∈ kv.2.toList, idx < edges0.size ∧ edges0[idx]!.group = kv.1
    refine id_bind_inv Pgrp Q ?_ ?_
    · apply forIn_range_inv (P := Pgrp)
      · intro kv hkv; simp at hkv
      · intro idx _ hidxLt groups hgrps
        simp only [Id.run_pure]
        intro ⟨g, mems⟩ hkv
        have hget : (groups.alter edges0[idx]!.group (fun ids => some ((ids.getD #[]).push idx)))[g]? = some mems :=
          Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hkv
        rw [Std.HashMap.getElem?_alter] at hget
        by_cases heqg : (edges0[idx]!.group == g) = true
        · simp only [heqg, ↓reduceIte, Option.some.injEq] at hget
          subst hget
          have hgeq : edges0[idx]!.group = g := beq_iff_eq.mp heqg
          refine ⟨by simp, fun j hj => ?_⟩
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hj
          rcases hj with h0 | rfl
          · cases hprev : groups[edges0[idx]!.group]? with
            | none => simp [hprev] at h0
            | some prev =>
              simp only [hprev, Option.getD_some] at h0
              have hpm := (hgrps (edges0[idx]!.group, prev)
                (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hprev)).2 j h0
              exact ⟨hpm.1, hpm.2.trans hgeq⟩
          · exact ⟨hidxLt, hgeq⟩
        · simp only [heqg, Bool.false_eq_true, ↓reduceIte] at hget
          exact hgrps (g, mems) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget)
    · intro groups hgrps
      let P2 (se : State × Array WitnessEdge) : Prop :=
        ∃ scopeOf',
          StateSoundWith c i spec se.1 scopeOf' ∧
          ExtendsState st se.1 scopeOf scopeOf' ∧
          se.2.size = edges0.size ∧
          (∀ k, k < edges0.size →
            se.2[k]!.role = edges0[k]!.role ∧ se.2[k]!.filler = edges0[k]!.filler ∧
            se.2[k]!.count = edges0[k]!.count ∧ se.2[k]!.group = edges0[k]!.group) ∧
          EdgesSound c i se.1 scopeOf' v se.2
      refine id_bind_inv P2 Q ?_ ?_
      · apply forIn_hashMap_inv (P := P2)
        · exact ⟨scopeOf, hs, ExtendsState.refl st scopeOf, rfl,
            fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, hmergeSound⟩
        · intro ⟨g, members⟩ hgm ⟨s, edges⟩ ⟨sc, hsS, hext, hsz, hsame, hcnt, hgrp⟩
          obtain ⟨hmemPos, hmemSpec⟩ := hgrps (g, members) hgm
          have hv' : v < s.rep.size := Nat.lt_of_lt_of_le hv hext.sizeLe
          have hfirstIdx : members[0]! < edges0.size ∧ edges0[members[0]!]!.group = g := by
            have h0lt : 0 < members.size := hmemPos
            have h0mem : members[0]! ∈ members.toList := by
              rw [getElem!_pos members 0 h0lt]; exact Array.getElem_mem_toList h0lt
            exact hmemSpec members[0]! h0mem
          let first := edges[members[0]!]!
          -- Invariant for (seed, required) loop over members
          let Psr (sr : Nat × Std.HashSet Nat) : Prop :=
            (∃ idx ∈ members.toList, sr.1 = edges[idx]!.filler) ∧
            (∀ h ∈ sr.2, ∃ idx ∈ members.toList,
              h = edges[idx]!.filler ∨ h ∈ (s.scopeFor c.index rsub v edges[idx]!.role).toList)
          refine id_bind_inv Psr (stepInv P2) ?_ ?_
          · apply forIn_array_inv (P := Psr)
            · refine ⟨⟨members[0]!, ?_, rfl⟩, fun _ h => by simp at h⟩
              rw [getElem!_pos members 0 hmemPos]; exact Array.getElem_mem_toList hmemPos
            · intro idx hidx ⟨seed, req⟩ ⟨⟨k0, hk0, hseed0⟩, hreq0⟩
              let req1 := req.insert edges[idx]!.filler
              let seed1 := min seed edges[idx]!.filler
              have hseed1 : ∃ k ∈ members.toList, seed1 = edges[k]!.filler := by
                dsimp only at hseed0
                by_cases hle : seed ≤ edges[idx]!.filler
                · exact ⟨k0, hk0, by dsimp only [seed1]; rw [Nat.min_eq_left hle, hseed0]⟩
                · exact ⟨idx, hidx, Nat.min_eq_right (Nat.le_of_not_le hle)⟩
              have hreq1 : ∀ h ∈ req1, ∃ k ∈ members.toList,
                  h = edges[k]!.filler ∨ h ∈ (s.scopeFor c.index rsub v edges[k]!.role).toList := by
                intro h hh
                rcases Std.HashSet.mem_insert.mp hh with heq | h0
                · exact ⟨idx, hidx, .inl (beq_iff_eq.mp heq).symm⟩
                · exact hreq0 h h0
              let Preq (rset : Std.HashSet Nat) : Prop :=
                ∀ h ∈ rset, ∃ k ∈ members.toList,
                  h = edges[k]!.filler ∨ h ∈ (s.scopeFor c.index rsub v edges[k]!.role).toList
              refine id_bind_inv Preq (stepInv Psr) ?_ ?_
              · apply forIn_array_inv (P := Preq) hreq1
                intro gf hgf rset hrset
                simp only [Id.run_pure]
                intro h hh
                rcases Std.HashSet.mem_insert.mp hh with heq | h0
                · exact ⟨idx, hidx, .inr (by rw [← beq_iff_eq.mp heq]; exact hgf)⟩
                · exact hrset h h0
              · intro rset hrset; simp only [Id.run_pure]; exact ⟨hseed1, hrset⟩
          · intro ⟨seed, required⟩ ⟨⟨kSeed, hkSeed, hseedEq⟩, hreqSpec⟩
            dsimp only at hseedEq
            split
            · simp only [Id.run_pure]
              exact ⟨sc, hsS, hext, hsz, hsame, hcnt, hgrp⟩
            · let scope := ((required.toList.filter (· != seed)).mergeSort (· ≤ ·)).toArray
              obtain ⟨sc', hs', hext', htlt, htrep, htsc⟩ :=
                ensureWitness_sound c i spec hsS seed scope initial hinit
              let target := (s.ensureWitness seed scope initial).1
              let next := (s.ensureWitness seed scope initial).2
              have hedges' := edgesSound_of_extends hext' hv' ⟨hcnt, hgrp⟩
              -- For any x satisfying nodePremise v x and any y witnessing group g in `edges`,
              -- y satisfies nodePremise target y!
              have htargetPrem : ∀ x, nodePremise c i next.rep sc' v x →
                  ∀ y, (∀ e ∈ edges.toList, e.group = g →
                    holdsOriented i (c.role e.role) x y ∧ holds i y (c.concept e.filler) ∧
                    nodePremise c i next.rep sc' e.target y) →
                  nodePremise c i next.rep sc' target y := by
                intro x hx y hy
                have hmemEdge : ∀ idx ∈ members.toList,
                    edges[idx]! ∈ edges.toList ∧ edges[idx]!.group = g := by
                  intro idx hidx
                  obtain ⟨hidxLt, hidxG⟩ := hmemSpec idx hidx
                  have hidxLt' : idx < edges.size := hsz ▸ hidxLt
                  refine ⟨by rw [getElem!_pos edges idx hidxLt']; exact Array.getElem_mem_toList hidxLt', ?_⟩
                  rw [(hsame idx hidxLt).2.2.2]; exact hidxG
                refine ⟨?_, ?_⟩
                · rw [htrep, hseedEq]
                  obtain ⟨heMem, heG⟩ := hmemEdge kSeed hkSeed
                  exact (hy edges[kSeed]! heMem heG).2.1
                · intro gf hgf
                  rw [htsc] at hgf
                  have hgf1 : gf ∈ required.toList.filter (· != seed) :=
                    (List.mergeSort_perm _ _).mem_iff.mp hgf
                  have hgf2 : gf ∈ required := Std.HashSet.mem_toList.mp (List.mem_filter.mp hgf1).1
                  obtain ⟨k, hk, hcase⟩ := hreqSpec gf hgf2
                  obtain ⟨heMem, heG⟩ := hmemEdge k hk
                  obtain ⟨hr, hf, _⟩ := hy edges[k]! heMem heG
                  rcases hcase with rfl | hscMem
                  · exact hf
                  · exact scopeFor_sound c i hm spec hsS hrsub hv' hscMem x ((hext'.nodePremise_iff hv' x).mp hx) y hr
              -- Loop modifying edges at indices in members
              let Pmod (ed : Array WitnessEdge) : Prop :=
                ed.size = edges0.size ∧
                (∀ k, k < edges0.size →
                  ed[k]!.role = edges0[k]!.role ∧ ed[k]!.filler = edges0[k]!.filler ∧
                  ed[k]!.count = edges0[k]!.count ∧ ed[k]!.group = edges0[k]!.group) ∧
                (∀ k, k < edges0.size → ed[k]! = edges[k]! ∨
                  (edges0[k]!.group = g ∧ ed[k]! = { edges[k]! with target := target }))
              refine id_bind_inv Pmod (stepInv P2) ?_ ?_
              · apply forIn_array_inv (P := Pmod) ⟨hsz, hsame, fun _ _ => .inl rfl⟩
                intro idx hidx ed ⟨hesz, hesame, healt⟩
                simp only [Id.run_pure]
                obtain ⟨hidxLt, hidxG⟩ := hmemSpec idx hidx
                have hidxLt' : idx < ed.size := hesz ▸ hidxLt
                refine ⟨by simp [hesz], ?_, ?_⟩
                · intro k hk
                  have hk' : k < ed.size := hesz ▸ hk
                  by_cases hik : idx = k
                  · subst hik
                    rw [getElem!_pos (ed.modify idx _) idx (by simp [hk']), Array.getElem_modify_self]
                    have hpos : ed[idx] = ed[idx]! := (getElem!_pos ed idx hk').symm
                    rw [hpos]; exact hesame idx hk
                  · rw [getElem!_pos (ed.modify idx _) k (by simp [hk']), Array.getElem_modify_of_ne hik]
                    have hpos : ed[k] = ed[k]! := (getElem!_pos ed k hk').symm
                    rw [hpos]; exact hesame k hk
                · intro k hk
                  have hk' : k < ed.size := hesz ▸ hk
                  by_cases hik : idx = k
                  · subst hik
                    right
                    refine ⟨hidxG, ?_⟩
                    rw [getElem!_pos (ed.modify idx _) idx (by simp [hk']), Array.getElem_modify_self]
                    have hpos : ed[idx] = ed[idx]! := (getElem!_pos ed idx hk').symm
                    rw [hpos]
                    rcases healt idx hk with h0 | ⟨_, h1⟩
                    · rw [h0]
                    · rw [h1]
                  · rw [getElem!_pos (ed.modify idx _) k (by simp [hk']), Array.getElem_modify_of_ne hik]
                    have hpos : ed[k] = ed[k]! := (getElem!_pos ed k hk').symm
                    rw [hpos]; exact healt k hk
              · intro ed ⟨hesz, hesame, healt⟩
                simp only [Id.run_pure]
                refine ⟨sc', hs', hext.trans hext', hesz, hesame, ?_, ?_⟩
                · intro e' he'
                  obtain ⟨k, hklt, rfl⟩ := List.mem_iff_getElem.mp he'
                  have hk0 : k < edges0.size := by rw [← hesz]; simpa [Array.length_toList] using hklt
                  have hkE : k < edges.size := hsz ▸ hk0
                  have hpos : ed[k] = ed[k]! := (getElem!_pos ed k (hesz ▸ hk0)).symm
                  have hposE : edges[k] = edges[k]! := (getElem!_pos edges k hkE).symm
                  simp only [Array.getElem_toList]
                  rw [hpos]
                  have hekMem : edges[k]! ∈ edges.toList := by rw [← hposE]; exact Array.getElem_mem_toList hkE
                  obtain ⟨htk, hgk, hck⟩ := hedges'.1 edges[k]! hekMem
                  have hgkEd : edges[k]!.group < ed.size := by rw [hesz, ← hsz]; exact hgk
                  rcases healt k hk0 with h0 | ⟨_, h1⟩
                  · rw [h0]; exact ⟨htk, hgkEd, hck⟩
                  · rw [h1]; exact ⟨htlt, hgkEd, hck⟩
                · intro g' ⟨e', he', he'g⟩ x hx
                  obtain ⟨k, hklt, rfl⟩ := List.mem_iff_getElem.mp he'
                  have hk0 : k < edges0.size := by rw [← hesz]; simpa [Array.length_toList] using hklt
                  have hkE : k < edges.size := hsz ▸ hk0
                  have hpos : ed[k] = ed[k]! := (getElem!_pos ed k (hesz ▸ hk0)).symm
                  have hposE : edges[k] = edges[k]! := (getElem!_pos edges k hkE).symm
                  have hgkE : edges[k]!.group = g' := by
                    simp only [Array.getElem_toList] at he'g
                    rw [hpos] at he'g
                    rw [(hsame k hk0).2.2.2, ← (hesame k hk0).2.2.2]; exact he'g
                  have hekMem : edges[k]! ∈ edges.toList := by rw [← hposE]; exact Array.getElem_mem_toList hkE
                  obtain ⟨y, hy⟩ := hedges'.2 g' ⟨edges[k]!, hekMem, hgkE⟩ x hx
                  refine ⟨y, fun e2 he2 he2g => ?_⟩
                  obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp he2
                  have hj0 : j < edges0.size := by rw [← hesz]; simpa [Array.length_toList] using hjlt
                  have hjE : j < edges.size := hsz ▸ hj0
                  have hposj : ed[j] = ed[j]! := (getElem!_pos ed j (hesz ▸ hj0)).symm
                  have hposEj : edges[j] = edges[j]! := (getElem!_pos edges j hjE).symm
                  have hejMem : edges[j]! ∈ edges.toList := by rw [← hposEj]; exact Array.getElem_mem_toList hjE
                  simp only [Array.getElem_toList] at he2g ⊢
                  rw [hposj] at he2g ⊢
                  have hgjE : edges[j]!.group = g' := by
                    rw [(hsame j hj0).2.2.2, ← (hesame j hj0).2.2.2]; exact he2g
                  rcases healt j hj0 with h0 | ⟨hg0eq, h1⟩
                  · rw [h0]; exact hy edges[j]! hejMem hgjE
                  · rw [h1]
                    obtain ⟨hr, hf, _⟩ := hy edges[j]! hejMem hgjE
                    have hg'eq : g' = g := by rw [← hgjE, (hsame j hj0).2.2.2, hg0eq]
                    subst hg'eq
                    exact ⟨hr, hf, htargetPrem x hx y hy⟩
      · intro ⟨s, edges⟩ ⟨sc, hsS, hext, hsz, _, hes⟩
        simp only [Id.run_pure]
        exact ⟨sc, hsS, hext, hsz.trans hmergeSz, hes⟩

