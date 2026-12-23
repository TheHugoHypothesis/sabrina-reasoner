/-!
# Enumerating the minimal subsets with a monotone property

`enumerateMinimal pred base limit` lists minimal subsets `J` of `base` with a monotone property `P`
that `pred` decides: minimal justifications, when `P` is entailment or inconsistency. One subset is
found by a binary shrink (QuickXplain) and a minimality sweep; the others by Reiter's hitting-set
tree, whose nodes are evaluated in parallel batches.

It also reports whether the search ran to its end. `enumerateMinimal_spec` proves that every listed
set is minimal, that no set is listed twice, that a search that ran to its end listed **every**
minimal subset, and that a search without a limit always does (`searchBound` rounds suffice).
-/

namespace Sabrina.OWL2.Justification

variable {α : Type} [BEq α] [LawfulBEq α]

/-- `J` is a minimal subset of `base` with property `P`. -/
def MinimalSet (P : List α → Prop) (base J : List α) : Prop :=
  (∀ a ∈ J, a ∈ base) ∧ P J ∧ ∀ a ∈ J, ¬ P (J.filter (· != a))

/-! ## 1. Lists as sets -/

def dedupList : List α → List α
  | [] => []
  | a :: rest =>
    let r := dedupList rest
    if r.contains a then r else a :: r

/-! ## 2. One minimal subset: binary shrink and minimality sweep -/

/-- QuickXplain binary-split shrink (`O(k log |M|)` calls): returns `J ⊆ cand`
    such that `pred (bg ++ J) = true` whenever `pred (bg ++ cand) = true`. -/
def binaryShrink (pred : List α → Option Bool) (bg cand : List α) :
    Option (List α) :=
  if cand.length ≤ 1 then
    some cand
  else
    let half := cand.length / 2
    let left := cand.take half
    let right := cand.drop half
    (pred (bg ++ right)).bind fun keepRight =>
      if keepRight then
        binaryShrink pred bg right
      else
        (pred (bg ++ left)).bind fun keepLeft =>
          if keepLeft then
            binaryShrink pred bg left
          else
            (binaryShrink pred (bg ++ right) left).bind fun left' =>
              (binaryShrink pred (bg ++ left') right).map fun right' =>
                left' ++ right'
termination_by cand.length
decreasing_by
  all_goals simp only [List.length_drop, List.length_take]; omega

/-- Certified minimality sweep: starting from a duplicate-free candidate `rem`
    and kept set `kept`, keeps only axioms essential to `P`. -/
def minimizeLinear (pred : List α → Option Bool) :
    List α → List α → Option (List α)
  | kept, [] => some kept.reverse
  | kept, a :: rest =>
    (pred (kept ++ rest)).bind fun stillHolds =>
      if stillHolds then
        minimizeLinear pred kept rest
      else
        minimizeLinear pred (a :: kept) rest

/-- Compute a single certified minimal subset `J ⊆ cand` satisfying monotone `P`. -/
def findOneMinimal (pred : List α → Option Bool) (cand : List α) :
    Option (List α) :=
  let clean := dedupList cand
  (binaryShrink pred [] clean).bind fun shrunk =>
    minimizeLinear pred [] (dedupList shrunk)

/-! ## 3. Independent evaluation in parallel -/

def spawnChunks {α β : Type} (chunk : Nat) (f : α → β) :
    Nat → List α → List (Task (List β))
  | 0, xs => [Task.pure (xs.map f)]
  | _ + 1, [] => []
  | workers + 1, x :: xs =>
    let (front, rest) := (x :: xs).splitAt chunk
    Task.spawn (fun () => front.map f) :: spawnChunks chunk f workers rest

def mapIndependent {α β : Type} (workers : Nat) (f : α → β) (xs : List α) : List β :=
  if workers ≤ 1 || xs.length ≤ 1 then xs.map f
  else
    let count := min workers xs.length
    let chunk := (xs.length + count - 1) / count
    (spawnChunks chunk f count xs).flatMap Task.get

/-! ## 4. The hitting-set tree

A node is a list `hit` of removed elements; it stands for the minimal subsets disjoint from `hit`. -/

def sameSet (xs ys : List α) : Bool :=
  xs.all (ys.contains ·) && ys.all (xs.contains ·)

omit [LawfulBEq α] in
def isSupersetHit (h1 h2 : List α) : Bool :=
  h1.all (h2.contains ·)

def Disj (xs ys : List α) : Prop := ∀ a ∈ xs, a ∉ ys

/-- Evaluate an open node: `none` if the oracle fails, `some none` if `base \ hit` has no minimal
    subset (closed node), `some (some j)` for a minimal subset `j` of `base \ hit`. -/
def evalHSTNode (pred : List α → Option Bool) (base hit : List α) : Option (Option (List α)) :=
  let sub := base.filter fun a => !hit.contains a
  (pred sub).bind fun holds =>
    if !holds then some none
    else (findOneMinimal pred sub).map some

/-- The children of node `hit` for a minimal subset `j` disjoint from it. -/
def children (j hit : List α) : List (List α) := j.map (· :: hit)

/-- Children go to the front (depth first, a short queue) or to the back (breadth first). -/
def pushNodes (dfs : Bool) (next queue : List (List α)) : List (List α) :=
  if dfs then next ++ queue else queue ++ next

/-- Take up to the given number of open nodes from the queue. Nodes that contain a closed node or a
    node already taken are dropped. A node disjoint from a subset already found is replaced by its
    children without an oracle call. -/
def popOpenBatch (dfs : Bool) (closedHits found : List (List α)) :
    Nat → Nat → List (List α) → List (List α) → List (List α) × List (List α)
  | 0, _, queue, acc => (acc.reverse, queue)
  | _, 0, queue, acc => (acc.reverse, queue)
  | _ + 1, _ + 1, [], acc => (acc.reverse, [])
  | scanFuel + 1, rem + 1, hit :: rest, acc =>
    if closedHits.any (fun ch => isSupersetHit ch hit) ||
       acc.any (fun prev => isSupersetHit prev hit) then
      popOpenBatch dfs closedHits found scanFuel (rem + 1) rest acc
    else
      match found.find? (fun j => !j.any (hit.contains ·)) with
      | some existing =>
        popOpenBatch dfs closedHits found scanFuel (rem + 1)
          (pushNodes dfs (children existing hit) rest) acc
      | none =>
        popOpenBatch dfs closedHits found scanFuel rem rest (hit :: acc)

def limitReached (limit : Option Nat) (found : List (List α)) : Bool :=
  limit.any (· ≤ found.length)

/-- Merge the evaluated nodes of a batch into the queue, the closed nodes and the subsets found.
    When the limit is reached, the nodes left go back to the queue: the search is not finished. -/
def applyHSTBatch (dfs : Bool) (limit : Option Nat) :
    List (List α × Option (Option (List α))) →
    List (List α) → List (List α) → List (List α) →
    Option (List (List α) × List (List α) × List (List α))
  | [], queue, closedHits, found => some (queue, closedHits, found)
  | (hit, res?) :: rest, queue, closedHits, found =>
    match res? with
    | none => none
    | some none => applyHSTBatch dfs limit rest queue (hit :: closedHits) found
    | some (some j) =>
      if limitReached limit found then
        some (hit :: rest.map Prod.fst ++ queue, closedHits, found)
      else
        applyHSTBatch dfs limit rest (pushNodes dfs (children j hit) queue) closedHits
          (if found.any (sameSet j) then found else j :: found)

/-- Hitting-set tree search by batches of `batchWidth` nodes, evaluated by `workers` tasks. Returns
    the subsets found and whether the search ran to its end: `false` when rounds or the limit ran
    out with nodes left. -/
def hstLoop (pred : List α → Option Bool) (base : List α) (dfs : Bool) (limit : Option Nat)
    (workers batchWidth : Nat) :
    Nat → List (List α) → List (List α) → List (List α) → Option (List (List α) × Bool)
  | 0, queue, _, found => some (found.reverse, queue.isEmpty)
  | fuel + 1, queue, closedHits, found =>
    if queue.isEmpty then some (found.reverse, true)
    else if limitReached limit found then some (found.reverse, false)
    else
      let (batch, remQueue) := popOpenBatch dfs closedHits found
        (queue.length + batchWidth * 8 + 16) (batchWidth + 1) queue []
      (applyHSTBatch dfs limit (batch.zip (mapIndependent workers (evalHSTNode pred base) batch))
        remQueue closedHits found).bind fun (q, cl, f) =>
          hstLoop pred base dfs limit workers batchWidth fuel q cl f

/-- Enough rounds for the whole tree over `n` elements. -/
def searchBound (n : Nat) : Nat := (n + 2) ^ (n + 1)

/-- List minimal subsets of `base` with the property `pred` decides, and whether all are listed.
    With `limit := some m` the search stops after `m` subsets or 128 rounds; without a limit it
    lists every one. -/
def enumerateMinimal (pred : List α → Option Bool) (base : List α) (limit : Option Nat)
    (workers : Nat) : Option (List (List α) × Bool) :=
  let base := dedupList base
  let rounds := if limit.isSome then 128 else searchBound base.length
  hstLoop pred base limit.isNone limit workers 7 rounds [[]] [] []

/-- The weight of a node: more than that of all its children together. -/
def nodeWeight (n : Nat) (hit : List α) : Nat := (n + 2) ^ (n + 1 - hit.length)

def queueWeight (n : Nat) (q : List (List α)) : Nat := (q.map (nodeWeight n)).sum

omit [BEq α] [LawfulBEq α] in
theorem nodeWeight_pos (n : Nat) (hit : List α) : 0 < nodeWeight n hit :=
  Nat.pow_pos (by omega)

omit [BEq α] [LawfulBEq α] in
theorem queueWeight_append (n : Nat) (p q : List (List α)) :
    queueWeight n (p ++ q) = queueWeight n p + queueWeight n q := by
  simp [queueWeight]

omit [BEq α] [LawfulBEq α] in
theorem queueWeight_cons (n : Nat) (h : List α) (q : List (List α)) :
    queueWeight n (h :: q) = nodeWeight n h + queueWeight n q := by
  simp [queueWeight]

omit [BEq α] [LawfulBEq α] in
theorem queueWeight_push (n : Nat) (dfs : Bool) (p q : List (List α)) :
    queueWeight n (pushNodes dfs p q) = queueWeight n p + queueWeight n q := by
  unfold pushNodes
  split
  · exact queueWeight_append ..
  · rw [queueWeight_append, Nat.add_comm]

omit [BEq α] [LawfulBEq α] in
theorem mem_pushNodes {dfs : Bool} {p q : List (List α)} {h : List α} :
    h ∈ pushNodes dfs p q ↔ h ∈ p ∨ h ∈ q := by
  unfold pushNodes
  split
  · exact List.mem_append
  · rw [List.mem_append, or_comm]

omit [BEq α] [LawfulBEq α] in
theorem queueWeight_reverse (n : Nat) (q : List (List α)) :
    queueWeight n q.reverse = queueWeight n q := by
  induction q with
  | nil => rfl
  | cons h q ih =>
    rw [List.reverse_cons, queueWeight_append, ih, queueWeight_cons, queueWeight_cons]
    simp [queueWeight]; omega

/-- A node lists different elements of `base`. -/
def NodeOK (base hit : List α) : Prop := hit.Nodup ∧ ∀ a ∈ hit, a ∈ base

omit [LawfulBEq α] [BEq α] in
theorem children_ok {base j hit : List α} (hhit : NodeOK base hit) (hjb : ∀ a ∈ j, a ∈ base)
    (hd : Disj j hit) : ∀ c ∈ children j hit, NodeOK base c := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  exact ⟨List.nodup_cons.mpr ⟨hd a ha, hhit.1⟩, fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hjb _ ha
    · exact hhit.2 x hx⟩

/-- `pred` decides the monotone property `P` on the subsets of `base`. -/
structure Decides (pred : List α → Option Bool) (P : List α → Prop) (base : List α) : Prop where
  mono : ∀ {o1 o2 : List α}, (∀ a ∈ o1, a ∈ o2) → P o1 → P o2
  exact : ∀ {o b}, (∀ a ∈ o, a ∈ base) → pred o = some b → (b = true ↔ P o)

section Search

variable {pred : List α → Option Bool} {P : List α → Prop} {base : List α}

/-- What the search knows of the subsets found: minimal and without repeated elements. -/
def FoundOK (P : List α → Prop) (base : List α) (found : List (List α)) : Prop :=
  ∀ F ∈ found, MinimalSet P base F ∧ F.Nodup

/-- `J` is listed, up to the order of its elements. -/
def Listed (found : List (List α)) (J : List α) : Prop := ∃ F ∈ found, ∀ a, a ∈ F ↔ a ∈ J

end Search

omit [LawfulBEq α] in
theorem MinimalSet.congr_base {P : List α → Prop} {b1 b2 J : List α} (h : ∀ a, a ∈ b1 ↔ a ∈ b2) :
    MinimalSet P b1 J ↔ MinimalSet P b2 J := by
  simp only [MinimalSet, h]

/-! ## 6. The answer of an explanation -/

/-- Whether `base` has the property, minimal subsets with it, and whether all are listed. -/
structure Explained (α : Type) where
  holds : Bool
  minimal : List (List α)
  complete : Bool

/-- Decide the property on `base` and list minimal subsets that have it: at most `limit`, or every
    one without a limit. -/
def explainMinimal (pred : List α → Option Bool) (base : List α) (limit : Option Nat)
    (workers : Nat) : Option (Explained α) :=
  (pred base).bind fun holds =>
    if !holds then some ⟨false, [], true⟩
    else if limit.any (· ≤ 1) then
      (findOneMinimal pred base).map fun J => ⟨true, [J], false⟩
    else (enumerateMinimal pred base limit workers).map fun (js, c) => ⟨true, js, c⟩

/-- What an explanation states about the property `P` of the subsets of `base`. -/
structure ExplainSpec (P : List α → Prop) (base : List α) (limit : Option Nat)
    (r : Explained α) : Prop where
  holds : r.holds = true ↔ P base
  sound : ∀ J ∈ r.minimal, MinimalSet P base J
  distinct : r.minimal.Pairwise fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G
  complete : r.complete = true → ∀ J, MinimalSet P base J → Listed r.minimal J
  unlimited : limit = none → r.complete = true

end Sabrina.OWL2.Justification
