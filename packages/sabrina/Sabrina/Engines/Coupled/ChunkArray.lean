/-!
# Chunked arrays for per-node search state

The coupled search keeps one entry per local node in several arrays, and a search step builds its
new state while the loops still hold the previous one, so the first write to each array copies it.
With tens of thousands of nodes that copy dominated the critical-ABox search (`ore_ont_16315`:
43 497 nodes).

A `ChunkArray α` stores its elements in chunks of 64. Writing to a shared one copies the chunk index
(`size / 64` pointers) and the one chunk written, instead of all `size` elements; reads take one more
indirection. Operations mirror `Array` so call sites read the same.
-/

namespace Sabrina.OWL2.SatGraph.Coupled

/-- An array stored as chunks of 64 elements; every chunk but the last is full. A one-field
structure, so it is compiled as its `chunks` array with no wrapper object. -/
structure ChunkArray (α : Type) where
  chunks : Array (Array α) := #[]
  deriving Inhabited

namespace ChunkArray

universe u v

variable {α β : Type}

@[inline] private def hi (i : Nat) : Nat := i >>> 6
@[inline] private def lo (i : Nat) : Nat := i &&& 63

/-- The product is not written as a shift: `<<<` on `Nat` always goes through big numbers. -/
@[inline] def size (a : ChunkArray α) : Nat :=
  let n := a.chunks.size
  if n == 0 then 0 else (n - 1) * 64 + (a.chunks.getD (n - 1) #[]).size

/-- The array of `n` copies of `v`. -/
def replicate (n : Nat) (v : α) : ChunkArray α := Id.run do
  let full := n / 64
  let mut cs : Array (Array α) := Array.mkEmpty (full + 1)
  for _ in [0:full] do cs := cs.push (Array.replicate 64 v)
  if n % 64 != 0 then cs := cs.push (Array.replicate (n % 64) v)
  return { chunks := cs }

/-- The elements of `a`, in order. -/
def ofArray (a : Array α) : ChunkArray α := Id.run do
  let mut cs : Array (Array α) := Array.mkEmpty (a.size / 64 + 1)
  let mut i := 0
  while i < a.size do
    cs := cs.push (a.extract i (i + 64))
    i := i + 64
  return { chunks := cs }

/-- The elements as an `Array`. -/
def toArray (a : ChunkArray α) : Array α := Id.run do
  let mut out : Array α := Array.mkEmpty a.size
  for c in a.chunks do out := out ++ c
  return out

@[inline] def isEmpty (a : ChunkArray α) : Bool := a.size == 0

@[inline] def get! [Inhabited α] (a : ChunkArray α) (i : Nat) : α :=
  (a.chunks[hi i]!)[lo i]!

@[inline] def getD (a : ChunkArray α) (i : Nat) (d : α) : α :=
  (a.chunks.getD (hi i) #[]).getD (lo i) d

@[inline] def get? (a : ChunkArray α) (i : Nat) : Option α :=
  (a.chunks.getD (hi i) #[])[lo i]?

/-- `a` with element `i` replaced by `v`; unchanged when `i` is out of range. -/
@[inline] def set! (a : ChunkArray α) (i : Nat) (v : α) : ChunkArray α :=
  { chunks := a.chunks.modify (hi i) (·.setIfInBounds (lo i) v) }

/-- `a` with element `i` replaced by `f` of it; unchanged when `i` is out of range. -/
@[inline] def modify (a : ChunkArray α) (i : Nat) (f : α → α) : ChunkArray α :=
  { chunks := a.chunks.modify (hi i) (·.modify (lo i) f) }

def push (a : ChunkArray α) (v : α) : ChunkArray α :=
  let n := a.chunks.size
  if n == 0 || (a.chunks.getD (n - 1) #[]).size == 64 then { chunks := a.chunks.push #[v] }
  else { chunks := a.chunks.modify (n - 1) (·.push v) }

@[inline] def foldl (f : β → α → β) (init : β) (a : ChunkArray α) : β :=
  a.chunks.foldl (fun acc c => c.foldl f acc) init

@[inline] def any (a : ChunkArray α) (p : α → Bool) : Bool := a.chunks.any (·.any p)

@[inline] def all (a : ChunkArray α) (p : α → Bool) : Bool := a.chunks.all (·.all p)

@[inline] def find? (a : ChunkArray α) (p : α → Bool) : Option α := a.chunks.findSome? (·.find? p)

/-- The elements with `p`, in order. -/
@[inline] def filter (a : ChunkArray α) (p : α → Bool) : ChunkArray α := ofArray (a.toArray.filter p)

def map (f : α → β) (a : ChunkArray α) : ChunkArray β :=
  { chunks := a.chunks.map (·.map f) }

instance [Inhabited α] : GetElem (ChunkArray α) Nat α (fun a i => i < a.size) where
  getElem a i _ := a.get! i

instance [Inhabited α] : GetElem? (ChunkArray α) Nat α (fun a i => i < a.size) where
  getElem? a i := a.get? i
  getElem! a i := a.get! i

/-- Iterate in order; `.done` stops at once. Inlined, so that the loop is compiled with its body: as a call per element,
the threads of the search fight over the reference counts of what the body uses (`ore_ont_9540`). -/
@[inline] protected def forIn {m : Type u → Type v} [Monad m] {β : Type u} (a : ChunkArray α) (init : β)
    (f : α → β → m (ForInStep β)) : m β := do
  let r ← forIn a.chunks (ForInStep.yield init) fun c st => do
    match st with
    | .done b => return .done (.done b)
    | .yield b0 =>
      let r ← forIn c (ForInStep.yield b0) fun x st2 => do
        match st2 with
        | .done b => return .done (.done b)
        | .yield b =>
          match ← f x b with
          | .done b' => return .done (.done b')
          | .yield b' => return .yield (.yield b')
      match r with
      | .done b => return .done (.done b)
      | .yield b => return .yield (.yield b)
  match r with
  | .done b => pure b
  | .yield b => pure b

@[inline] instance {m : Type u → Type v} [Monad m] : ForIn m (ChunkArray α) α where
  forIn x b f := ChunkArray.forIn x b f

end ChunkArray

/-- Per-node priority bits (`0..4`) as a flat `ByteArray`, with exact per-chunk counts once
`withCounts` turns them on: for each 64-node chunk, how many entries carry each bit, and how many
carry any. A scan for the next node with a bit then skips a clean chunk with one test. Small search
states never turn counts on and pay nothing for them. Copying a shared one is one `memcpy` of a byte
per node. Counts only look at bits `0..4`. -/
structure DirtyArray where
  data : ByteArray := ByteArray.empty
  cnt : ByteArray := ByteArray.empty
  counted : Bool := false
  deriving Inhabited

namespace DirtyArray

@[inline] def size (a : DirtyArray) : Nat := a.data.size
@[inline] def get! (a : DirtyArray) (i : Nat) : UInt8 := a.data.get! i
@[inline] def getD (a : DirtyArray) (i : Nat) (d : UInt8) : UInt8 :=
  if i < a.data.size then a.data.get! i else d

/-- Whether chunk `c` may hold an entry with bit `k` (`k = 5`: any bit). Without counts, and for
chunks past them, the answer is `true`. -/
@[inline] def chunkHas (a : DirtyArray) (c k : Nat) : Bool :=
  let j := c * 6 + k
  if a.counted && j < a.cnt.size then a.cnt.get! j != 0 else true

@[inline] private def bump (cnt : ByteArray) (j : Nat) (o n : Bool) : ByteArray :=
  if o == n then cnt else cnt.set! j (if n then cnt.get! j + 1 else cnt.get! j - 1)

private def adjust (cnt : ByteArray) (c : Nat) (old new : UInt8) : ByteArray :=
  let base := c * 6
  let cnt := bump cnt base (old &&& 1 != 0) (new &&& 1 != 0)
  let cnt := bump cnt (base + 1) (old &&& 2 != 0) (new &&& 2 != 0)
  let cnt := bump cnt (base + 2) (old &&& 4 != 0) (new &&& 4 != 0)
  let cnt := bump cnt (base + 3) (old &&& 8 != 0) (new &&& 8 != 0)
  let cnt := bump cnt (base + 4) (old &&& 16 != 0) (new &&& 16 != 0)
  bump cnt (base + 5) (old &&& 31 != 0) (new &&& 31 != 0)

private def setCounted (a : DirtyArray) (i : Nat) (old v : UInt8) : DirtyArray :=
  { a with data := a.data.set! i v, cnt := adjust a.cnt (i >>> 6) old v }

/-- `a` with entry `i` set to `v`; unchanged when `i` is out of range. -/
@[inline] def set! (a : DirtyArray) (i : Nat) (v : UInt8) : DirtyArray :=
  if !a.counted then { a with data := a.data.set! i v }
  else if i < a.data.size then
    let old := a.data.get! i
    if old == v then a else setCounted a i old v
  else a

private def pushCount (cnt : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  let cnt := if i &&& 63 == 0 then
      cnt.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0
    else cnt
  adjust cnt (i >>> 6) 0 v

def push (a : DirtyArray) (v : UInt8) : DirtyArray :=
  if a.counted then { a with data := a.data.push v, cnt := pushCount a.cnt a.size v }
  else { a with data := a.data.push v }

/-- `a` with counts on (built in one pass when off). -/
def withCounts (a : DirtyArray) : DirtyArray := Id.run do
  if a.counted then return a
  let mut cnt := ByteArray.empty
  for i in [0:a.data.size] do
    cnt := pushCount cnt i (a.data.get! i)
  return { a with cnt, counted := true }

/-- Counts start off. -/
def ofArray (xs : Array UInt8) : DirtyArray := { data := ⟨xs⟩ }

instance : GetElem (DirtyArray) Nat UInt8 (fun a i => i < a.size) where
  getElem a i _ := a.get! i

instance : GetElem? (DirtyArray) Nat UInt8 (fun a i => i < a.size) where
  getElem? a i := if i < a.data.size then some (a.data.get! i) else none
  getElem! a i := a.get! i

end DirtyArray

end Sabrina.OWL2.SatGraph.Coupled
