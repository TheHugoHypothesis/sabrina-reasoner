import Sabrina.Logics.ALC.RoleTheory

namespace Sabrina.ALC

def hasRoot (root : Concept) (pool : List Row) : Bool :=
  pool.any (fun row => decide (root ∈ row))

/-- A model certificate gives the rows of a finite domain. The role relations
are computed from the rows and checked closure rather than serialized as edges. -/
def checkModelUnder (rules : RoleTheory) (tbox : TBox) (root : Concept) (pool : List Row) : Bool :=
  let cs := closure tbox root
  pool.all (localCheck cs tbox) && pool.all (fun row => hasWitnesses cs pool row (admitsUnder cs rules)) && hasRoot root pool

def rowModel (cs : List Concept) (pool : List Row) (rules : RoleTheory)
    (inhabited : Nonempty {row : Row // row ∈ pool}) : Interpretation where
  Domain := {row : Row // row ∈ pool}
  nonempty := inhabited
  atom name row := .atom name ∈ row.val
  role r src dst := admitsUnder cs rules r src.val dst.val = true

/-- The row realized by an element of an arbitrary model, including infinite models. -/
noncomputable def realized (cs : List Concept) (i : Interpretation) (x : i.Domain) : Row := by
  classical
  exact cs.filter (fun c => decide (holds i x c))

def prune (cs : List Concept) (pool : List Row)
    (edge : String → Row → Row → Bool := admitsEdge cs) : List Row :=
  pool.filter (fun row => hasWitnesses cs pool row edge)

/-- Replay pruning for at most the given number of rounds. Stop early at a fixed point. -/
def pruneRoundsWith (cs : List Concept) (edge : String → Row → Row → Bool) : Nat → List Row → List Row
  | 0, pool => pool
  | n + 1, pool =>
    let next := prune cs pool edge
    if next = pool then pool else pruneRoundsWith cs edge n next

/-- A refutation certificate is a bound on the number of rounds needed to
eliminate every row that contains the query. Checking it replays the elimination. -/
def checkRefutationUnder (rules : RoleTheory) (tbox : TBox) (root : Concept) (rounds : Nat) : Bool :=
  !hasRoot root (pruneRoundsWith (closure tbox root) (admitsUnder (closure tbox root) rules) rounds (candidates tbox root))

abbrev checkModel := checkModelUnder []

abbrev checkRefutation := checkRefutationUnder []

end Sabrina.ALC
