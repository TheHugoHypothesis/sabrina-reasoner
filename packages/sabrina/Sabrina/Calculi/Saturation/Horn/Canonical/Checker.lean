import Sabrina.Calculi.Saturation.Horn.Canonical.Model

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

/-! ### 4. Parallel Axiom Checker & Soundness Theorem -/

/-- Check `∀ y, r(x, y) → P y` using `neighbors?` in $O(\text{deg}(x))$. -/
def allNeighborsCheck (m : CBCanonicalModel) (r : ObjectProperty) (x : Nat) (p : Nat → Bool) : Bool :=
  match m.neighbors? r x with
  | some ys => ys.all p
  | none => allRangeSeq p 0 m.numNodes

private theorem allNeighborsCheck_iff {dm : DatatypeMap} {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) (hne : 0 < m.numNodes)
    (r : ObjectProperty) (x : Fin m.numNodes) (p : Nat → Bool) :
    allNeighborsCheck m r x.val p = true ↔
      ∀ y : Fin m.numNodes, objectHolds (m.toInterpretation dm hne) r x y → p y.val = true := by
  unfold allNeighborsCheck
  have hnb := neighbors?_spec (dm := dm) hadj hne r x
  cases hnr : m.neighbors? r x.val with
  | some ys =>
    rw [hnr] at hnb
    obtain ⟨hsort, hiff⟩ := hnb
    rw [array_all_iff']
    constructor
    · intro h y hry; exact h y.val ((hiff y).mp hry)
    · intro h y hy; exact h ⟨y, strictSorted_lt_of_mem hsort hy⟩ ((hiff ⟨y, _⟩).mpr hy)
  | none =>
    rw [hnr] at hnb
    rw [allRangeSeq_iff]
    constructor
    · intro h y _; exact h y.val (Nat.zero_le _) y.isLt
    · intro h y _ hylt; exact h ⟨y, hylt⟩ (hnb ⟨y, hylt⟩)

/-- Check `rolePath m rs x z → m.hasObjEdge s x z` for all `z` reachable from `x` along `rs`. -/
def checkRoleChainFrom (m : CBCanonicalModel) (s : ObjectProperty) (x : Nat) :
    List ObjectProperty → Nat → Bool
  | [], cur => m.hasObjEdge s x cur
  | r :: rs, cur => allNeighborsCheck m r cur (fun nxt => checkRoleChainFrom m s x rs nxt)

private theorem checkRoleChainFrom_sound {dm : DatatypeMap} {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) (hne : 0 < m.numNodes)
    (s : ObjectProperty) (x : Fin m.numNodes) :
    ∀ (rs : List ObjectProperty) (cur : Fin m.numNodes),
      checkRoleChainFrom m s x.val rs cur.val = true →
      ∀ z : Fin m.numNodes, rolePath (m.toInterpretation dm hne) rs cur z →
        objectHolds (m.toInterpretation dm hne) s x z
  | [], cur, hchk, z, hpath => by
    simp only [rolePath] at hpath; subst hpath
    simp only [checkRoleChainFrom] at hchk
    cases s <;> exact hchk
  | r :: rs, cur, hchk, z, hpath => by
    simp only [rolePath] at hpath
    obtain ⟨nxt, hr, hrest⟩ := hpath
    simp only [checkRoleChainFrom] at hchk
    have hnxt := (allNeighborsCheck_iff hadj hne r cur _).mp hchk nxt hr
    exact checkRoleChainFrom_sound hadj hne s x rs nxt hnxt z hrest

private def checkDisjointGo (m : CBCanonicalModel) (x : Nat) (seenTrue : Bool) : List ClassExpr → Bool
  | [] => true
  | c :: rest =>
    match evalClassExpr m x c with
    | none => false
    | some false => checkDisjointGo m x seenTrue rest
    | some true => if seenTrue then false else checkDisjointGo m x true rest

private def checkDisjointUnionGo (m : CBCanonicalModel) (x : Nat) (cnt : Nat) : List ClassExpr → Option Nat
  | [] => some cnt
  | c :: rest =>
    match evalClassExpr m x c with
    | none => none
    | some false => checkDisjointUnionGo m x cnt rest
    | some true => checkDisjointUnionGo m x (cnt + 1) rest

/-- Check `p` on every node in `cands?` (or all `0 .. m.numNodes - 1` when `none`). -/
def checkNodes (m : CBCanonicalModel) (cands? : Option (Array Nat)) (p : Nat → Bool) : Bool :=
  match cands? with
  | some xs => xs.all p
  | none => allRangeSeq p 0 m.numNodes

private theorem checkNodes_sound {m : CBCanonicalModel} {cands? : Option (Array Nat)}
    {p : Nat → Bool} (hchk : checkNodes m cands? p = true)
    (x : Fin m.numNodes) (hmem : ∀ xs, cands? = some xs → x.val ∈ xs.toList) :
    p x.val = true := by
  unfold checkNodes at hchk
  cases hc : cands? with
  | none =>
    rw [hc, allRangeSeq_iff] at hchk
    exact hchk x.val (Nat.zero_le _) x.isLt
  | some xs => rw [hc] at hchk; exact array_all_iff'.mp hchk x.val (hmem xs hc)

/-- Candidate source nodes that can have an outgoing `r`-edge in `m` (`none` = all nodes). -/
def roleSourceNodes? (m : CBCanonicalModel) : ObjectProperty → Option (Array Nat)
  | .named p =>
    if p == topObjectProperty then none
    else if p == bottomObjectProperty then some #[]
    else some (m.roleOutNodes.getD p #[])
  | .inverse p =>
    if p == topObjectProperty then none
    else if p == bottomObjectProperty then some #[]
    else some (m.roleInNodes.getD p #[])

private theorem roleSourceNodes?_complete {dm : DatatypeMap} {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) (hne : 0 < m.numNodes)
    (r : ObjectProperty) {xs : Array Nat} (h : roleSourceNodes? m r = some xs)
    (x y : Fin m.numNodes) (hxy : objectHolds (m.toInterpretation dm hne) r x y) :
    x.val ∈ xs.toList := by
  cases r with
  | named p =>
    unfold roleSourceNodes? at h
    by_cases ht : p = topObjectProperty
    · subst ht; simp at h
    · by_cases hb : p = bottomObjectProperty
      · subst hb
        have hbot : False := (m.toInterpretation dm hne).bottomObjectExt x y hxy
        exact hbot.elim
      · have hnt : (p == topObjectProperty) = false := beq_false_of_ne ht
        have hnb : (p == bottomObjectProperty) = false := beq_false_of_ne hb
        simp only [hnt, hnb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hout : (m.outNeighbors p x.val).contains y.val = true := by
          simpa [objectHolds, CBCanonicalModel.toInterpretation, CBCanonicalModel.hasNamedEdge,
                 hnt, hnb] using hxy
        exact adjConsistent_roleOut_mem hadj x.isLt hout
  | inverse p =>
    unfold roleSourceNodes? at h
    by_cases ht : p = topObjectProperty
    · subst ht; simp at h
    · by_cases hb : p = bottomObjectProperty
      · subst hb
        have hbot : False := (m.toInterpretation dm hne).bottomObjectExt y x hxy
        exact hbot.elim
      · have hnt : (p == topObjectProperty) = false := beq_false_of_ne ht
        have hnb : (p == bottomObjectProperty) = false := beq_false_of_ne hb
        simp only [hnt, hnb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hout : (m.outNeighbors p y.val).contains x.val = true := by
          simpa [objectHolds, CBCanonicalModel.toInterpretation, CBCanonicalModel.hasNamedEdge,
                 hnt, hnb] using hxy
        have hin : (m.inNeighbors p x.val).contains y.val = true :=
          (adjConsistent_in_iff hadj p x.isLt y.isLt).mpr hout
        exact adjConsistent_roleIn_mem hadj x.isLt hin

/-- Predecessor nodes of `ys` along `r` (nodes `x` with `r(x, y)` for some `y ∈ ys`),
    aborting and returning `none` if the total size would exceed `limit`. -/
def rolePredecessors? (m : CBCanonicalModel) (r : ObjectProperty) (ys : Array Nat) (limit : Nat) :
    Option (Array Nat) :=
  match r with
  | .named p =>
    if p == topObjectProperty then none
    else if p == bottomObjectProperty then some #[]
    else
      ys.foldl (fun acc? y =>
        match acc? with
        | none => none
        | some acc =>
          let xs := m.inNeighbors p y
          if acc.size + xs.size > limit then none
          else some (acc ++ xs)) (some #[])
  | .inverse p =>
    if p == topObjectProperty then none
    else if p == bottomObjectProperty then some #[]
    else
      ys.foldl (fun acc? y =>
        match acc? with
        | none => none
        | some acc =>
          let xs := m.outNeighbors p y
          if acc.size + xs.size > limit then none
          else some (acc ++ xs)) (some #[])

private theorem foldl_append_limit_mem {ys : List Nat} {f : Nat → Array Nat} {limit : Nat}
    {acc0 res : Array Nat}
    (h : ys.foldl (fun acc? y =>
      match acc? with
      | none => none
      | some acc =>
        let xs := f y
        if acc.size + xs.size > limit then none
        else some (acc ++ xs)) (some acc0) = some res) :
    (∀ z ∈ acc0.toList, z ∈ res.toList) ∧
    (∀ y ∈ ys, ∀ z ∈ (f y).toList, z ∈ res.toList) := by
  induction ys generalizing acc0 with
  | nil =>
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hz => hz, fun _ hy => nomatch hy⟩
  | cons y tl ih =>
    simp only [List.foldl_cons] at h
    split at h
    · have hnone : tl.foldl (fun acc? y =>
        match acc? with
        | none => none
        | some acc =>
          let xs := f y
          if acc.size + xs.size > limit then none
          else some (acc ++ xs)) none = none := by
        clear h ih
        induction tl with
        | nil => rfl
        | cons _ _ ih' => exact ih'
      rw [hnone] at h; cases h
    · obtain ⟨hacc, htl⟩ := ih h
      refine ⟨fun z hz => hacc z (by simpa using Or.inl hz), fun y' hy' z hz => ?_⟩
      rcases List.mem_cons.mp hy' with rfl | hmem
      · exact hacc z (by simpa using Or.inr hz)
      · exact htl y' hmem z hz

private theorem rolePredecessors?_complete {dm : DatatypeMap} {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) (hne : 0 < m.numNodes)
    (r : ObjectProperty) {ys res : Array Nat} {limit : Nat}
    (h : rolePredecessors? m r ys limit = some res)
    (x y : Fin m.numNodes) (hxy : objectHolds (m.toInterpretation dm hne) r x y)
    (hy : y.val ∈ ys.toList) :
    x.val ∈ res.toList := by
  cases r with
  | named p =>
    unfold rolePredecessors? at h
    by_cases ht : p = topObjectProperty
    · subst ht; simp at h
    · by_cases hb : p = bottomObjectProperty
      · subst hb; exact ((m.toInterpretation dm hne).bottomObjectExt x y hxy).elim
      · have hnt : (p == topObjectProperty) = false := beq_false_of_ne ht
        have hnb : (p == bottomObjectProperty) = false := beq_false_of_ne hb
        simp only [hnt, hnb, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList] at h
        have ⟨_, hmem⟩ := foldl_append_limit_mem h
        have hout : (m.outNeighbors p x.val).contains y.val = true := by
          simpa [objectHolds, CBCanonicalModel.toInterpretation, CBCanonicalModel.hasNamedEdge, hnt, hnb] using hxy
        have hin := (adjConsistent_in_iff hadj p y.isLt x.isLt).mpr hout
        exact hmem y.val hy x.val (by simpa [Array.contains_iff_mem] using hin)
  | inverse p =>
    unfold rolePredecessors? at h
    by_cases ht : p = topObjectProperty
    · subst ht; simp at h
    · by_cases hb : p = bottomObjectProperty
      · subst hb; exact ((m.toInterpretation dm hne).bottomObjectExt y x hxy).elim
      · have hnt : (p == topObjectProperty) = false := beq_false_of_ne ht
        have hnb : (p == bottomObjectProperty) = false := beq_false_of_ne hb
        simp only [hnt, hnb, Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList] at h
        have ⟨_, hmem⟩ := foldl_append_limit_mem h
        have hout : (m.outNeighbors p y.val).contains x.val = true := by
          simpa [objectHolds, CBCanonicalModel.toInterpretation, CBCanonicalModel.hasNamedEdge, hnt, hnb] using hxy
        exact hmem y.val hy x.val (by simpa [Array.contains_iff_mem] using hout)

/-- Candidate nodes where `ClassExpr` can hold in `m` (`none` = all nodes).
    Intersects/unions support sets and projects existential fillers backward along
    `inAdj`/`outAdj` so nested expressions like `∃has_part.(PATO_1 ⊓ ∃inheres_in.UBERON_2)`
    evaluate in $O(\text{filler-support})$ instead of scanning every `has_part` source. -/
def candidateNodes? (m : CBCanonicalModel) : ClassExpr → Option (Array Nat)
  | .named c =>
    if c == thing then none
    else if c == nothing then some #[]
    else some (m.clsNodes.getD c #[])
  | .intersection a b =>
    match candidateNodes? m a, candidateNodes? m b with
    | some xa, some xb => if xa.size ≤ xb.size then some xa else some xb
    | some xa, none => some xa
    | none, some xb => some xb
    | none, none => none
  | .union a b =>
    match candidateNodes? m a, candidateNodes? m b with
    | some xa, some xb => some (xa ++ xb)
    | _, _ => none
  | .objectSome r f | .objectMin (_ + 1) r f | .objectExact (_ + 1) r f =>
    match roleSourceNodes? m r with
    | none => none
    | some srcs =>
      match candidateNodes? m f with
      | some ys =>
        if ys.size ≤ srcs.size then
          match rolePredecessors? m r ys srcs.size with
          | some preds => some preds
          | none => some srcs
        else some srcs
      | none => some srcs
  | .objectSelf r => roleSourceNodes? m r
  | _ => none

theorem candidateNodes?_exist_complete {dm : DatatypeMap} {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) (hne : 0 < m.numNodes)
    (r : ObjectProperty) (f : ClassExpr) {xs : Array Nat}
    (ihf : ∀ {ys : Array Nat}, candidateNodes? m f = some ys →
      ∀ (y : Fin m.numNodes), classHolds (m.toInterpretation dm hne) y f → y.val ∈ ys.toList)
    (h : (match roleSourceNodes? m r with
      | none => none
      | some srcs =>
        match candidateNodes? m f with
        | some ys =>
          if ys.size ≤ srcs.size then
            match rolePredecessors? m r ys srcs.size with
            | some preds => some preds
            | none => some srcs
          else some srcs
        | none => some srcs) = some xs)
    (x y : Fin m.numNodes) (hxy : objectHolds (m.toInterpretation dm hne) r x y)
    (hyf : classHolds (m.toInterpretation dm hne) y f) :
    x.val ∈ xs.toList := by
  cases hsrc : roleSourceNodes? m r with
  | none => simp [hsrc] at h
  | some srcs =>
    simp only [hsrc] at h
    cases hf : candidateNodes? m f with
    | none =>
      simp only [hf, Option.some.injEq] at h
      subst h
      exact roleSourceNodes?_complete hadj hne r hsrc x y hxy
    | some ys =>
      simp only [hf] at h
      split at h
      · cases hpred : rolePredecessors? m r ys srcs.size with
        | none =>
          simp only [hpred, Option.some.injEq] at h
          subst h
          exact roleSourceNodes?_complete hadj hne r hsrc x y hxy
        | some preds =>
          simp only [hpred, Option.some.injEq] at h
          subst h
          exact rolePredecessors?_complete hadj hne r hpred x y hxy (ihf hf y hyf)
      · simp only [Option.some.injEq] at h
        subst h
        exact roleSourceNodes?_complete hadj hne r hsrc x y hxy

theorem candidateNodes?_complete {dm : DatatypeMap} {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) (hne : 0 < m.numNodes) :
    ∀ (e : ClassExpr) {xs : Array Nat},
      candidateNodes? m e = some xs →
      ∀ (x : Fin m.numNodes), classHolds (m.toInterpretation dm hne) x e →
      x.val ∈ xs.toList
  | .named c, xs, h, x, hx => by
    unfold candidateNodes? at h
    by_cases ht : c = thing
    · subst ht; simp at h
    · by_cases hn : c = nothing
      · subst hn; exact ((m.toInterpretation dm hne).nothingExt x hx).elim
      · have hnt : (c == thing) = false := beq_false_of_ne ht
        have hnn : (c == nothing) = false := beq_false_of_ne hn
        simp only [hnt, hnn, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hct : (m.nodeClasses.getD x.val {}).contains c = true := by
          simpa [classHolds, CBCanonicalModel.toInterpretation, CBCanonicalModel.hasCls,
                 hnt, hnn] using hx
        exact adjConsistent_cls_mem hadj x.isLt hct
  | .intersection a b, xs, h, x, ⟨hxa, hxb⟩ => by
    unfold candidateNodes? at h
    cases ha : candidateNodes? m a <;> cases hb : candidateNodes? m b <;>
      simp only [ha, hb] at h
    · cases h
    · cases h; exact candidateNodes?_complete hadj hne b hb x hxb
    · cases h; exact candidateNodes?_complete hadj hne a ha x hxa
    · split at h <;> cases h
      · exact candidateNodes?_complete hadj hne a ha x hxa
      · exact candidateNodes?_complete hadj hne b hb x hxb
  | .union a b, xs, h, x, hx => by
    unfold candidateNodes? at h
    cases ha : candidateNodes? m a <;> cases hb : candidateNodes? m b <;>
      simp only [ha, hb] at h
    · cases h
    · cases h
    · cases h
    · cases h
      rcases hx with hxa | hxb
      · exact by simpa using Or.inl (candidateNodes?_complete hadj hne a ha x hxa)
      · exact by simpa using Or.inr (candidateNodes?_complete hadj hne b hb x hxb)
  | .objectSome r f, xs, h, x, ⟨y, hxy, hyf⟩ =>
    candidateNodes?_exist_complete hadj hne r f (candidateNodes?_complete hadj hne f) h x y hxy hyf
  | .objectSelf r, xs, h, x, hxx =>
    roleSourceNodes?_complete hadj hne r h x x hxx
  | .objectMin (_ + 1) r f, xs, h, x, ⟨ys, hlen, _, hpy⟩ => by
    cases ys with
    | nil => simp at hlen
    | cons y _ =>
      have ⟨hxy, hyf⟩ := hpy y (List.mem_cons_self ..)
      exact candidateNodes?_exist_complete hadj hne r f (candidateNodes?_complete hadj hne f) h x y hxy hyf
  | .objectExact (_ + 1) r f, xs, h, x, ⟨⟨ys, hlen, _, hpy⟩, _⟩ => by
    cases ys with
    | nil => simp at hlen
    | cons y _ =>
      have ⟨hxy, hyf⟩ := hpy y (List.mem_cons_self ..)
      exact candidateNodes?_exist_complete hadj hne r f (candidateNodes?_complete hadj hne f) h x y hxy hyf
  | .objectMin 0 _ _, _, h, _, _ => by cases h
  | .objectExact 0 _ _, _, h, _, _ => by cases h
  | .complement _, _, h, _, _ => by cases h
  | .oneOf _, _, h, _, _ => by cases h
  | .objectAll _ _, _, h, _, _ => by cases h
  | .objectValue _ _, _, h, _, _ => by cases h
  | .objectMax _ _ _, _, h, _, _ => by cases h
  | .dataSome _ _, _, h, _, _ => by cases h
  | .dataAll _ _, _, h, _, _ => by cases h
  | .dataValue _ _, _, h, _, _ => by cases h
  | .dataMin _ _ _, _, h, _, _ => by cases h
  | .dataMax _ _ _, _, h, _, _ => by cases h
  | .dataExact _ _ _, _, h, _, _ => by cases h

/-- Helper for pairwise `DisjointObjectProperties` checking in `checkCBAxiom`. -/
def checkDisjointObjProps (m : CBCanonicalModel) : List ObjectProperty → Bool
  | [] => true
  | r :: rest =>
    rest.all (fun s =>
      checkNodes m (roleSourceNodes? m r) fun x =>
        allNeighborsCheck m r x (fun y => !m.hasObjEdge s x y)) &&
    checkDisjointObjProps m rest

/-- Check a single `Axiom` on `m` in $O(\text{support})$ using inverted indices
    (assuming `checkAdjConsistent m`). -/
def checkCBAxiom (m : CBCanonicalModel) : Axiom → Bool
  | .subClassOf a b =>
    checkNodes m (candidateNodes? m a) fun x =>
      match evalClassExpr m x a with
      | some false => true
      | some true => evalClassExpr m x b == some true
      | none => false
  | .equivalentClasses cs =>
    match cs with
    | [] | [_] => true
    | [c0, c1] =>
      match candidateNodes? m c0, candidateNodes? m c1 with
      | some xs0, some xs1 =>
        let chk (x : Nat) : Bool :=
          match evalClassExpr m x c0, evalClassExpr m x c1 with
          | some v0, some v1 => v0 == v1
          | _, _ => false
        xs0.all chk && xs1.all chk
      | _, _ =>
        allRangeSeq (fun x =>
          match evalClassExpr m x c0 with
          | none => false
          | some v0 => evalClassExpr m x c1 == some v0) 0 m.numNodes
    | c0 :: rest =>
      allRangeSeq (fun x =>
        match evalClassExpr m x c0 with
        | none => false
        | some v0 => rest.all fun c => evalClassExpr m x c == some v0) 0 m.numNodes
  | .disjointClasses cs =>
    match cs with
    | [a, b] =>
      let cands? := match candidateNodes? m a, candidateNodes? m b with
        | some xa, some xb => if xa.size ≤ xb.size then some xa else some xb
        | some xa, none => some xa
        | none, some xb => some xb
        | none, none => none
      checkNodes m cands? (fun x => checkDisjointGo m x false [a, b])
    | _ =>
      allRangeSeq (fun x => checkDisjointGo m x false cs) 0 m.numNodes
  | .disjointUnion h cs =>
    allRangeSeq (fun x =>
      let hx := m.hasCls h x
      match checkDisjointUnionGo m x 0 cs with
      | none => false
      | some cnt => if hx then cnt == 1 else cnt == 0) 0 m.numNodes
  | .subObjectProperty r s =>
    checkNodes m (roleSourceNodes? m r) fun x =>
      allNeighborsCheck m r x (fun y => m.hasObjEdge s x y)
  | .subObjectPropertyChain rs s =>
    let cands? := match rs with
      | r0 :: _ => roleSourceNodes? m r0
      | [] => none
    checkNodes m cands? (fun x => checkRoleChainFrom m s x rs x)
  | .equivalentObjectProperties rs =>
    match rs with
    | [] | [_] => true
    | r0 :: rest =>
      rest.all fun r =>
        checkNodes m (roleSourceNodes? m r0) (fun x => allNeighborsCheck m r0 x (fun y => m.hasObjEdge r x y)) &&
        checkNodes m (roleSourceNodes? m r) (fun x => allNeighborsCheck m r x (fun y => m.hasObjEdge r0 x y))
  | .inverseObjectProperties r s =>
    checkNodes m (roleSourceNodes? m r) (fun x => allNeighborsCheck m r x (fun y => m.hasObjEdge s y x)) &&
    checkNodes m (roleSourceNodes? m s) (fun x => allNeighborsCheck m s x (fun y => m.hasObjEdge r y x))
  | .symmetricObjectProperty r =>
    checkNodes m (roleSourceNodes? m r) fun x =>
      allNeighborsCheck m r x (fun y => m.hasObjEdge r y x)
  | .transitiveObjectProperty r =>
    checkNodes m (roleSourceNodes? m r) fun x =>
      allNeighborsCheck m r x (fun y =>
        allNeighborsCheck m r y (fun z => m.hasObjEdge r x z))
  | .reflexiveObjectProperty r =>
    allRangeSeq (fun x => m.hasObjEdge r x x) 0 m.numNodes
  | .irreflexiveObjectProperty r =>
    checkNodes m (roleSourceNodes? m r) fun x => !m.hasObjEdge r x x
  | .asymmetricObjectProperty r =>
    checkNodes m (roleSourceNodes? m r) fun x =>
      allNeighborsCheck m r x (fun y => !m.hasObjEdge r y x)
  | .disjointObjectProperties rs => checkDisjointObjProps m rs
  | .objectPropertyDomain r dom =>
    checkNodes m (roleSourceNodes? m r) fun x =>
      match m.neighbors? r x with
      | some ys => if ys.isEmpty then true else evalClassExpr m x dom == some true
      | none => evalClassExpr m x dom == some true
  | .objectPropertyRange r rng =>
    checkNodes m (roleSourceNodes? m r) fun x =>
      allNeighborsCheck m r x (fun y => evalClassExpr m y rng == some true)
  | .functionalObjectProperty r =>
    checkNodes m (roleSourceNodes? m r) fun x =>
      match m.neighbors? r x with
      | some ys => ys.size ≤ 1
      | none => m.numNodes ≤ 1
  | .inverseFunctionalObjectProperty r =>
    checkNodes m (roleSourceNodes? m r.converse) fun x =>
      match m.neighbors? r.converse x with
      | some ys => ys.size ≤ 1
      | none => m.numNodes ≤ 1
  | _ => false

/-- Parallel kernel-verified model checker for `o` on `CBCanonicalModel`. -/
def checkCBCanonicalModel (o : Ontology) (m : CBCanonicalModel) (numWorkers : Nat := 8) : Bool :=
  let axArr := o.toArray
  checkAdjConsistent m numWorkers &&
  allRangePar axArr.size (fun idx =>
    match axArr[idx]? with
    | some ax => checkCBAxiom m ax
    | none => false) numWorkers

private theorem hasObjEdge_iff {dm : DatatypeMap} {m : CBCanonicalModel} {hne : 0 < m.numNodes}
    (r : ObjectProperty) (x y : Fin m.numNodes) :
    m.hasObjEdge r x.val y.val = true ↔ objectHolds (m.toInterpretation dm hne) r x y := by
  cases r <;> rfl

theorem pairwise_of_all_not {α : Type} {P : α → Prop} :
    ∀ {ls : List α}, (∀ c ∈ ls, ¬ P c) → ls.Pairwise (fun a b => ¬ (P a ∧ P b))
  | [], _ => List.Pairwise.nil
  | d :: _tl, hnone =>
    List.pairwise_cons.mpr
      ⟨fun _ _ ⟨hdx, _⟩ => hnone d (List.mem_cons_self ..) hdx,
       pairwise_of_all_not (fun e he => hnone e (List.mem_cons_of_mem _ he))⟩

private theorem checkDisjointGo_sound (dm : DatatypeMap) {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) (hne : 0 < m.numNodes) (x : Fin m.numNodes) :
    ∀ (cs : List ClassExpr) (seenTrue : Bool),
      checkDisjointGo m x.val seenTrue cs = true →
      (seenTrue = true → ∀ c ∈ cs, ¬ classHolds (m.toInterpretation dm hne) x c) ∧
      cs.Pairwise (fun a b => ¬ (classHolds (m.toInterpretation dm hne) x a ∧
                                  classHolds (m.toInterpretation dm hne) x b))
  | [], _, _ => ⟨(fun _ _ h => nomatch h), List.Pairwise.nil⟩
  | c :: rest, seenTrue, h => by
    unfold checkDisjointGo at h
    cases hc : evalClassExpr m x.val c with
    | none => simp [hc] at h
    | some v =>
      have ihc := evalClassExpr_iff dm hadj hne c x v hc
      cases v with
      | false =>
        simp only [hc] at h
        have ⟨hrestS, hrestP⟩ := checkDisjointGo_sound dm hadj hne x rest seenTrue h
        constructor
        · intro hs d hd
          rcases List.mem_cons.mp hd with rfl | hmem
          · intro hcx; exact Bool.false_ne_true (ihc.mpr hcx)
          · exact hrestS hs d hmem
        · refine List.pairwise_cons.mpr ⟨fun d _ ⟨hcx, _⟩ => Bool.false_ne_true (ihc.mpr hcx), hrestP⟩
      | true =>
        cases seenTrue with
        | true => simp [hc] at h
        | false =>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          have ⟨hrestS, hrestP⟩ := checkDisjointGo_sound dm hadj hne x rest true h
          refine ⟨(fun hf => nomatch hf), List.pairwise_cons.mpr ⟨fun d hd ⟨_, hdx⟩ => hrestS rfl d hd hdx, hrestP⟩⟩

private theorem checkDisjointUnionGo_ge (m : CBCanonicalModel) (x : Nat) :
    ∀ (ls : List ClassExpr) (a k : Nat), checkDisjointUnionGo m x a ls = some k → a ≤ k
  | [], a, k, hk => by simp only [checkDisjointUnionGo, Option.some.injEq] at hk; omega
  | d :: tl, a, k, hk => by
    unfold checkDisjointUnionGo at hk
    cases hd : evalClassExpr m x d with
    | none => simp [hd] at hk
    | some v =>
      cases v <;> simp only [hd] at hk
      · exact checkDisjointUnionGo_ge m x tl a k hk
      · have := checkDisjointUnionGo_ge m x tl (a + 1) k hk; omega

private theorem checkDisjointUnionGo_sound (dm : DatatypeMap) {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) (hne : 0 < m.numNodes) (x : Fin m.numNodes) :
    ∀ (cs : List ClassExpr) (acc cnt : Nat),
      checkDisjointUnionGo m x.val acc cs = some cnt →
      (cnt = acc → ∀ c ∈ cs, ¬ classHolds (m.toInterpretation dm hne) x c) ∧
      (cnt = acc + 1 → (∃ c ∈ cs, classHolds (m.toInterpretation dm hne) x c) ∧
        cs.Pairwise (fun a b => ¬ (classHolds (m.toInterpretation dm hne) x a ∧
                                    classHolds (m.toInterpretation dm hne) x b)))
  | [], acc, cnt, h => by
    simp only [checkDisjointUnionGo, Option.some.injEq] at h; subst h
    exact ⟨(fun _ _ hm => nomatch hm), (fun h' => by omega)⟩
  | c :: rest, acc, cnt, h => by
    unfold checkDisjointUnionGo at h
    cases hc : evalClassExpr m x.val c with
    | none => simp [hc] at h
    | some v =>
      have ihc := evalClassExpr_iff dm hadj hne c x v hc
      cases v with
      | false =>
        simp only [hc] at h
        obtain ⟨h0, h1⟩ := checkDisjointUnionGo_sound dm hadj hne x rest acc cnt h
        constructor
        · intro heq d hd
          rcases List.mem_cons.mp hd with rfl | hmem
          · intro hcx; exact Bool.false_ne_true (ihc.mpr hcx)
          · exact h0 heq d hmem
        · intro heq
          obtain ⟨⟨d, hd, hdx⟩, hpw⟩ := h1 heq
          exact ⟨⟨d, List.mem_cons_of_mem _ hd, hdx⟩,
                 List.pairwise_cons.mpr ⟨fun e _ ⟨hcx, _⟩ => Bool.false_ne_true (ihc.mpr hcx), hpw⟩⟩
      | true =>
        simp only [hc] at h
        obtain ⟨h0, _⟩ := checkDisjointUnionGo_sound dm hadj hne x rest (acc + 1) cnt h
        have hle := checkDisjointUnionGo_ge m x.val rest (acc + 1) cnt h
        constructor
        · intro heq; omega
        · intro heq
          refine ⟨⟨c, List.mem_cons_self .., ihc.mp rfl⟩,
                  List.pairwise_cons.mpr ⟨fun d hd ⟨_, hdx⟩ => h0 heq d hd hdx,
                    pairwise_of_all_not (h0 heq)⟩⟩

theorem checkCBAxiom_sound {dm : DatatypeMap} {m : CBCanonicalModel} {w : Nat}
    (hadj : checkAdjConsistent m w = true) (hne : 0 < m.numNodes) {ax : Axiom}
    (hchk : checkCBAxiom m ax = true) :
    axiomHolds (m.toInterpretation dm hne) ax := by
  cases ax with
  | subClassOf a b =>
    simp only [checkCBAxiom] at hchk
    intro x hax
    have hx := checkNodes_sound hchk x (fun xs hc => candidateNodes?_complete hadj hne a hc x hax)
    cases ha : evalClassExpr m x.val a with
    | none => simp [ha] at hx
    | some v =>
      have iha := evalClassExpr_iff dm hadj hne a x v ha
      cases v with
      | false => exact absurd (iha.mpr hax) Bool.false_ne_true
      | true =>
        simp only [ha, beq_iff_eq] at hx
        exact (evalClassExpr_iff dm hadj hne b x true hx).mp rfl
  | equivalentClasses cs =>
    cases cs with
    | nil => intro a ha; cases ha
    | cons c0 rest =>
      cases rest with
      | nil =>
        intro a ha b hb x
        have := List.mem_singleton.mp ha; have := List.mem_singleton.mp hb
        subst_vars; rfl
      | cons c1 tl =>
        cases tl with
        | nil =>
          have hiff01 : ∀ x : Fin m.numNodes,
              classHolds (m.toInterpretation dm hne) x c0 ↔
              classHolds (m.toInterpretation dm hne) x c1 := by
            intro x
            unfold checkCBAxiom at hchk
            dsimp only at hchk
            cases hc0 : candidateNodes? m c0 with
            | none =>
              rw [hc0] at hchk; dsimp only at hchk
              rw [allRangeSeq_iff] at hchk
              have hx := hchk x.val (Nat.zero_le _) x.isLt
              cases h0 : evalClassExpr m x.val c0 with
              | none => simp [h0] at hx
              | some v0 =>
                simp only [h0, beq_iff_eq] at hx
                exact (evalClassExpr_iff dm hadj hne c0 x v0 h0).symm.trans
                      (evalClassExpr_iff dm hadj hne c1 x v0 hx)
            | some xs0 =>
              cases hc1 : candidateNodes? m c1 with
              | none =>
                rw [hc0, hc1] at hchk; dsimp only at hchk
                rw [allRangeSeq_iff] at hchk
                have hx := hchk x.val (Nat.zero_le _) x.isLt
                cases h0 : evalClassExpr m x.val c0 with
                | none => simp [h0] at hx
                | some v0 =>
                  simp only [h0, beq_iff_eq] at hx
                  exact (evalClassExpr_iff dm hadj hne c0 x v0 h0).symm.trans
                        (evalClassExpr_iff dm hadj hne c1 x v0 hx)
              | some xs1 =>
                rw [hc0, hc1] at hchk; dsimp only at hchk
                obtain ⟨h0all, h1all⟩ := (Bool.and_eq_true _ _).mp hchk
                constructor
                · intro hx0
                  have hmem0 := candidateNodes?_complete hadj hne c0 hc0 x hx0
                  have hx := array_all_iff'.mp h0all x.val hmem0
                  cases he0 : evalClassExpr m x.val c0 with
                  | none => simp [he0] at hx
                  | some v0 =>
                    cases he1 : evalClassExpr m x.val c1 with
                    | none => simp [he0, he1] at hx
                    | some v1 =>
                      simp only [he0, he1, beq_iff_eq] at hx
                      subst hx
                      exact (evalClassExpr_iff dm hadj hne c1 x v0 he1).mp
                        ((evalClassExpr_iff dm hadj hne c0 x v0 he0).mpr hx0)
                · intro hx1
                  have hmem1 := candidateNodes?_complete hadj hne c1 hc1 x hx1
                  have hx := array_all_iff'.mp h1all x.val hmem1
                  cases he0 : evalClassExpr m x.val c0 with
                  | none => simp [he0] at hx
                  | some v0 =>
                    cases he1 : evalClassExpr m x.val c1 with
                    | none => simp [he0, he1] at hx
                    | some v1 =>
                      simp only [he0, he1, beq_iff_eq] at hx
                      subst hx
                      exact (evalClassExpr_iff dm hadj hne c0 x v0 he0).mp
                        ((evalClassExpr_iff dm hadj hne c1 x v0 he1).mpr hx1)
          intro a ha b hb x
          rcases List.mem_cons.mp ha with rfl | ha1
          · rcases List.mem_cons.mp hb with rfl | hb1
            · rfl
            · rw [List.mem_singleton.mp hb1]; exact hiff01 x
          · rw [List.mem_singleton.mp ha1]
            rcases List.mem_cons.mp hb with rfl | hb1
            · exact (hiff01 x).symm
            · rw [List.mem_singleton.mp hb1]
        | cons c2 tl2 =>
          simp only [checkCBAxiom, allRangeSeq_iff] at hchk
          intro a ha b hb x
          have hx := hchk x.val (Nat.zero_le _) x.isLt
          cases h0 : evalClassExpr m x.val c0 with
          | none => simp [h0] at hx
          | some v0 =>
            simp only [h0, List.all_eq_true, beq_iff_eq] at hx
            have heval : ∀ c ∈ c0 :: c1 :: c2 :: tl2, evalClassExpr m x.val c = some v0 := by
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hmem
              · exact h0
              · exact hx c hmem
            have iha := evalClassExpr_iff dm hadj hne a x v0 (heval a ha)
            have ihb := evalClassExpr_iff dm hadj hne b x v0 (heval b hb)
            exact iha.symm.trans ihb
  | disjointClasses cs =>
    match cs with
    | [a, b] =>
      simp only [checkCBAxiom] at hchk
      refine List.pairwise_cons.mpr ⟨fun d hd x ⟨hxa, hxd⟩ => ?_,
        List.pairwise_cons.mpr ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩⟩
      rcases List.mem_singleton.mp hd with rfl
      have hx : checkDisjointGo m x.val false [a, d] = true := by
        apply checkNodes_sound hchk x
        intro xs hc
        cases ha : candidateNodes? m a <;> cases hb : candidateNodes? m d <;>
          simp only [ha, hb] at hc
        · cases hc
        · cases hc; exact candidateNodes?_complete hadj hne d hb x hxd
        · cases hc; exact candidateNodes?_complete hadj hne a ha x hxa
        · split at hc <;> cases hc
          · exact candidateNodes?_complete hadj hne a ha x hxa
          · exact candidateNodes?_complete hadj hne d hb x hxd
      have hpw := (checkDisjointGo_sound dm hadj hne x [a, d] false hx).2
      exact (List.pairwise_cons.mp hpw).1 d (List.mem_singleton.mpr rfl) ⟨hxa, hxd⟩
    | [] => exact List.Pairwise.nil
    | [a] => exact List.pairwise_cons.mpr ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
    | a :: b :: c :: rest =>
      simp only [checkCBAxiom, allRangeSeq_iff] at hchk
      have hpw : ∀ x : Fin m.numNodes,
          (a :: b :: c :: rest).Pairwise (fun u v => ¬ (classHolds (m.toInterpretation dm hne) x u ∧
                                      classHolds (m.toInterpretation dm hne) x v)) :=
        fun x => (checkDisjointGo_sound dm hadj hne x (a :: b :: c :: rest) false (hchk x.val (Nat.zero_le _) x.isLt)).2
      clear hchk
      generalize hls : (a :: b :: c :: rest) = ls at hpw ⊢
      clear hls
      induction ls with
      | nil => exact List.Pairwise.nil
      | cons u tl ih =>
        refine List.pairwise_cons.mpr ⟨fun v hv x => ?_, ih (fun x => (List.pairwise_cons.mp (hpw x)).2)⟩
        exact (List.pairwise_cons.mp (hpw x)).1 v hv
  | disjointUnion h cs =>
    simp only [checkCBAxiom, allRangeSeq_iff] at hchk
    have hper : ∀ x : Fin m.numNodes,
        (m.hasCls h x.val = true ↔ ∃ c ∈ cs, classHolds (m.toInterpretation dm hne) x c) ∧
        cs.Pairwise (fun a b => ¬ (classHolds (m.toInterpretation dm hne) x a ∧
                                    classHolds (m.toInterpretation dm hne) x b)) := by
      intro x
      have hx := hchk x.val (Nat.zero_le _) x.isLt
      cases hg : checkDisjointUnionGo m x.val 0 cs with
      | none => simp [hg] at hx
      | some cnt =>
        simp only [hg] at hx
        obtain ⟨h0, h1⟩ := checkDisjointUnionGo_sound dm hadj hne x cs 0 cnt hg
        cases hh : m.hasCls h x.val with
        | true =>
          simp only [hh, ↓reduceIte, beq_iff_eq] at hx
          obtain ⟨hex, hpw⟩ := h1 hx
          exact ⟨⟨fun _ => hex, fun _ => rfl⟩, hpw⟩
        | false =>
          simp only [hh, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hx
          have hnone := h0 hx
          exact ⟨⟨fun hf => absurd hf Bool.false_ne_true, fun ⟨c, hc, hcx⟩ => absurd hcx (hnone c hc)⟩,
                 pairwise_of_all_not hnone⟩
    refine ⟨fun x => (hper x).1, ?_⟩
    have hpw := fun x => (hper x).2
    clear hper hchk
    induction cs with
    | nil => exact List.Pairwise.nil
    | cons a rest ih =>
      refine List.pairwise_cons.mpr ⟨fun b hb x => ?_, ih (fun x => (List.pairwise_cons.mp (hpw x)).2)⟩
      exact (List.pairwise_cons.mp (hpw x)).1 b hb
  | subObjectProperty r s =>
    simp only [checkCBAxiom] at hchk
    intro x y hry
    have hx := checkNodes_sound hchk x (fun xs hc => roleSourceNodes?_complete hadj hne r hc x y hry)
    exact (hasObjEdge_iff s x y).mp ((allNeighborsCheck_iff hadj hne r x _).mp hx y hry)
  | subObjectPropertyChain rs s =>
    simp only [checkCBAxiom] at hchk
    intro x y hpath
    have hx : checkRoleChainFrom m s x.val rs x.val = true := by
      apply checkNodes_sound hchk x
      intro xs hc
      cases rs with
      | nil => cases hc
      | cons r0 tl =>
        obtain ⟨nxt, hr0, _⟩ := hpath
        exact roleSourceNodes?_complete hadj hne r0 hc x nxt hr0
    exact checkRoleChainFrom_sound hadj hne s x rs x hx y hpath
  | equivalentObjectProperties rs =>
    cases rs with
    | nil => intro r hr; cases hr
    | cons r0 rest =>
      cases rest with
      | nil =>
        intro r hr s hs x y
        have := List.mem_singleton.mp hr; have := List.mem_singleton.mp hs
        subst_vars; rfl
      | cons r1 tl =>
        simp only [checkCBAxiom, List.all_eq_true] at hchk
        have hiff0 : ∀ r ∈ r0 :: r1 :: tl, ∀ x y,
            objectHolds (m.toInterpretation dm hne) r0 x y ↔
            objectHolds (m.toInterpretation dm hne) r x y := by
          intro r hr x y
          rcases List.mem_cons.mp hr with rfl | hmem
          · rfl
          · have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp (hchk r hmem)
            constructor
            · intro h
              have hx := checkNodes_sound h1 x (fun xs hc => roleSourceNodes?_complete hadj hne r0 hc x y h)
              exact (hasObjEdge_iff r x y).mp ((allNeighborsCheck_iff hadj hne r0 x _).mp hx y h)
            · intro h
              have hx := checkNodes_sound h2 x (fun xs hc => roleSourceNodes?_complete hadj hne r hc x y h)
              exact (hasObjEdge_iff r0 x y).mp ((allNeighborsCheck_iff hadj hne r x _).mp hx y h)
        intro r hr s hs x y
        exact (hiff0 r hr x y).symm.trans (hiff0 s hs x y)
  | inverseObjectProperties r s =>
    simp only [checkCBAxiom, Bool.and_eq_true] at hchk
    obtain ⟨h1, h2⟩ := hchk
    intro x y
    constructor
    · intro h
      have hx := checkNodes_sound h1 x (fun xs hc => roleSourceNodes?_complete hadj hne r hc x y h)
      exact (hasObjEdge_iff s y x).mp ((allNeighborsCheck_iff hadj hne r x _).mp hx y h)
    · intro h
      have hy := checkNodes_sound h2 y (fun xs hc => roleSourceNodes?_complete hadj hne s hc y x h)
      exact (hasObjEdge_iff r x y).mp ((allNeighborsCheck_iff hadj hne s y _).mp hy x h)
  | symmetricObjectProperty r =>
    simp only [checkCBAxiom] at hchk
    intro x y h
    have hx := checkNodes_sound hchk x (fun xs hc => roleSourceNodes?_complete hadj hne r hc x y h)
    exact (hasObjEdge_iff r y x).mp ((allNeighborsCheck_iff hadj hne r x _).mp hx y h)
  | transitiveObjectProperty r =>
    simp only [checkCBAxiom] at hchk
    intro x y z hxy hyz
    have hx := checkNodes_sound hchk x (fun xs hc => roleSourceNodes?_complete hadj hne r hc x y hxy)
    have hy := (allNeighborsCheck_iff hadj hne r x _).mp hx y hxy
    exact (hasObjEdge_iff r x z).mp ((allNeighborsCheck_iff hadj hne r y _).mp hy z hyz)
  | reflexiveObjectProperty r =>
    simp only [checkCBAxiom, allRangeSeq_iff] at hchk
    intro x
    exact (hasObjEdge_iff r x x).mp (hchk x.val (Nat.zero_le _) x.isLt)
  | irreflexiveObjectProperty r =>
    simp only [checkCBAxiom] at hchk
    intro x hxx
    have hx := checkNodes_sound hchk x (fun xs hc => roleSourceNodes?_complete hadj hne r hc x x hxx)
    have htrue := (hasObjEdge_iff r x x).mpr hxx
    rw [htrue] at hx; cases hx
  | asymmetricObjectProperty r =>
    simp only [checkCBAxiom] at hchk
    intro x y hxy hyx
    have hx := checkNodes_sound hchk x (fun xs hc => roleSourceNodes?_complete hadj hne r hc x y hxy)
    have hy := (allNeighborsCheck_iff hadj hne r x _).mp hx y hxy
    have htrue := (hasObjEdge_iff r y x).mpr hyx
    rw [htrue] at hy; cases hy
  | disjointObjectProperties rs =>
    simp only [checkCBAxiom] at hchk
    induction rs with
    | nil => exact List.Pairwise.nil
    | cons r rest ih =>
      simp only [checkDisjointObjProps, Bool.and_eq_true, List.all_eq_true] at hchk
      refine List.pairwise_cons.mpr ⟨fun s hs x y ⟨hxy, hsxy⟩ => ?_, ih hchk.2⟩
      have hrs := hchk.1 s hs
      have hx := checkNodes_sound hrs x (fun xs hc => roleSourceNodes?_complete hadj hne r hc x y hxy)
      have hy := (allNeighborsCheck_iff hadj hne r x _).mp hx y hxy
      have htrue := (hasObjEdge_iff s x y).mpr hsxy
      rw [htrue] at hy; cases hy
  | objectPropertyDomain r dom =>
    simp only [checkCBAxiom] at hchk
    intro x y hxy
    have hx := checkNodes_sound hchk x (fun xs hc => roleSourceNodes?_complete hadj hne r hc x y hxy)
    have hnb := neighbors?_spec (dm := dm) hadj hne r x
    cases hnr : m.neighbors? r x.val with
    | some ys =>
      rw [hnr] at hx hnb
      have hyin := hnb.2 y |>.mp hxy
      have hne_ys : ys.isEmpty = false := by
        cases h : ys.isEmpty with
        | false => rfl
        | true =>
          have hsz : ys.size = 0 := by simpa [Array.isEmpty] using h
          have : ys.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz)
          rw [this] at hyin; cases hyin
      simp only [hne_ys, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hx
      exact (evalClassExpr_iff dm hadj hne dom x true hx).mp rfl
    | none =>
      rw [hnr] at hx
      simp only [beq_iff_eq] at hx
      exact (evalClassExpr_iff dm hadj hne dom x true hx).mp rfl
  | objectPropertyRange r rng =>
    simp only [checkCBAxiom] at hchk
    intro x y hxy
    have hx := checkNodes_sound hchk x (fun xs hc => roleSourceNodes?_complete hadj hne r hc x y hxy)
    have hy := (allNeighborsCheck_iff hadj hne r x _).mp hx y hxy
    exact (evalClassExpr_iff dm hadj hne rng y true (beq_iff_eq.mp hy)).mp rfl
  | functionalObjectProperty r =>
    simp only [checkCBAxiom] at hchk
    intro x y z hxy hxz
    have hx := checkNodes_sound hchk x (fun xs hc => roleSourceNodes?_complete hadj hne r hc x y hxy)
    have hnb := neighbors?_spec (dm := dm) hadj hne r x
    cases hnr : m.neighbors? r x.val with
    | some ys =>
      rw [hnr] at hx hnb
      simp only [decide_eq_true_eq] at hx
      have hyin := (hnb.2 y).mp hxy
      have hzin := (hnb.2 z).mp hxz
      obtain ⟨iy, hiy, heqy⟩ := List.getElem_of_mem hyin
      obtain ⟨iz, hiz, heqz⟩ := List.getElem_of_mem hzin
      have hlen : ys.toList.length ≤ 1 := by simpa using hx
      have h0 : iy = iz := by omega
      subst h0
      exact Fin.ext (heqy.symm.trans heqz)
    | none =>
      rw [hnr] at hx; simp only [decide_eq_true_eq] at hx
      exact Fin.ext (by omega)
  | inverseFunctionalObjectProperty r =>
    simp only [checkCBAxiom] at hchk
    intro x y z hyx hzx
    have hxy : objectHolds (m.toInterpretation dm hne) r.converse x y :=
      (objectHolds_converse _ r x y).mpr hyx
    have hxz : objectHolds (m.toInterpretation dm hne) r.converse x z :=
      (objectHolds_converse _ r x z).mpr hzx
    have hx := checkNodes_sound hchk x (fun xs hc => roleSourceNodes?_complete hadj hne r.converse hc x y hxy)
    have hnb := neighbors?_spec (dm := dm) hadj hne r.converse x
    cases hnr : m.neighbors? r.converse x.val with
    | some ys =>
      rw [hnr] at hx hnb
      simp only [decide_eq_true_eq] at hx
      have hyin := (hnb.2 y).mp hxy
      have hzin := (hnb.2 z).mp hxz
      obtain ⟨iy, hiy, heqy⟩ := List.getElem_of_mem hyin
      obtain ⟨iz, hiz, heqz⟩ := List.getElem_of_mem hzin
      have hlen : ys.toList.length ≤ 1 := by simpa using hx
      have h0 : iy = iz := by omega
      subst h0
      exact Fin.ext (heqy.symm.trans heqz)
    | none =>
      rw [hnr] at hx; simp only [decide_eq_true_eq] at hx
      exact Fin.ext (by omega)
  | _ => cases hchk

/-- Headline soundness theorem for `checkCBCanonicalModel`:
    if `checkCBCanonicalModel o m w = true`, then `m` defines a valid OWL 2 Direct Semantics
    model of `o` for every `DatatypeMap`. -/
theorem checkCBCanonicalModel_sound {dm : DatatypeMap} {o : Ontology} {m : CBCanonicalModel}
    {numWorkers : Nat} (hcheck : checkCBCanonicalModel o m numWorkers = true) :
    ∃ hne : 0 < m.numNodes, satisfies (m.toInterpretation dm hne) o := by
  unfold checkCBCanonicalModel at hcheck
  simp only [Bool.and_eq_true, allRangePar_iff] at hcheck
  obtain ⟨hadj, haxs⟩ := hcheck
  have hne : 0 < m.numNodes := by
    unfold checkAdjConsistent at hadj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
    exact hadj.1.1.1
  refine ⟨hne, fun ax hax => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hax
  have hidx' : idx < o.toArray.size := by simpa using hidx
  have hchk := haxs idx hidx'
  have hget : o.toArray[idx]? = some o[idx] := by
    rw [Array.getElem?_eq_getElem hidx']; rfl
  rw [hget] at hchk
  exact checkCBAxiom_sound hadj hne hchk

/-- Counterexample refutation theorem: a verified `CBCanonicalModel` with a node `x` where
    `m.hasCls a x = true` and `m.hasCls b x = false` refutes `o ⊨ a ⊑ b`. -/
theorem checkCBCanonicalModel_counter_sub {dm : DatatypeMap} {o : Ontology} {m : CBCanonicalModel}
    {numWorkers : Nat} (hcheck : checkCBCanonicalModel o m numWorkers = true)
    {a b : IRI} {x : Nat} (hx : x < m.numNodes)
    (ha : m.hasCls a x = true) (hb : m.hasCls b x = false) :
    ¬ Entails dm o [.subClassOf (.named a) (.named b)] := by
  obtain ⟨hne, hsat⟩ := checkCBCanonicalModel_sound (dm := dm) hcheck
  intro hent
  obtain ⟨assign, hq⟩ := hent (m.toInterpretation dm hne) (satisfies_models hsat)
  have hsub := hq _ (List.mem_singleton.mpr rfl) ⟨x, hx⟩ ha
  change m.hasCls b x = true at hsub
  rw [hb] at hsub
  cases hsub

/-- Satisfiability witness theorem: a verified `CBCanonicalModel` with `m.hasCls a x = true`
    certifies `o ⊭ a ⊑ owl:Nothing`. -/
theorem checkCBCanonicalModel_witness_sat {dm : DatatypeMap} {o : Ontology} {m : CBCanonicalModel}
    {numWorkers : Nat} (hcheck : checkCBCanonicalModel o m numWorkers = true)
    {a : IRI} {x : Nat} (hx : x < m.numNodes) (ha : m.hasCls a x = true) :
    ¬ Entails dm o [.subClassOf (.named a) (.named nothing)] :=
  checkCBCanonicalModel_counter_sub hcheck hx ha (by simp [CBCanonicalModel.hasCls, thing, nothing])


end Sabrina.OWL2.HornCB
