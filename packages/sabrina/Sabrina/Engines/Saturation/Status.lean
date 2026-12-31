import Sabrina.Engines.Saturation.Status.Nodes
import Sabrina.Engines.Saturation.Status.Characteristics
import Sabrina.Engines.Saturation.Status.Chains

/-! The status pass over a saturated graph: which nodes are critical, and which at-mosts are tight. -/

namespace Sabrina.OWL2.SatGraph

open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned

variable {p : Problem}

/-- Find a supported positive sub-conjunct of `k` that must appear in `lab` for `k` not to
    be refuted by `conjRefutedAt`. -/
private def unsupConjKey (t : Table) (unsupArr : Array Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
    if decide (k < t.concepts.size) && !unsupArr.getD k true then some k
    else if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => (unsupConjKey t unsupArr fuel l).orElse fun _ => unsupConjKey t unsupArr fuel r
      | _ => none
    else none

/-- Whether `lab` refutes the conjunction `k`: it lacks a supported conjunct, or has the dual of a conjunct.
`unsupArr` and `dualArr` hold `isUnsupportedAntecedent` and the dual of every concept. Mirrors `conjRefutedBool`. -/
private def conjRefutedAt (t : Table) (unsupArr : Array Bool) (dualArr : Array (Option Nat))
    (lab : Std.HashSet Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if decide (k < t.concepts.size) && !unsupArr.getD k true && !lab.contains k then true
    else if (match dualArr.getD k none with
        | some nk => lab.contains nk
        | none => false) then true
    else if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => conjRefutedAt t unsupArr dualArr lab fuel l ||
          conjRefutedAt t unsupArr dualArr lab fuel r
      | _ => false
    else false

/-- Axioms `lhs ⊑ rhs` that saturation does not apply, on nodes that do not refute `lhs` and lack `rhs`. A supported
conjunct of `lhs` serves as key, so that a node looks only at the axioms whose key it has. -/
private def StatusAcc.checkUnsupportedAxioms (acc : StatusAcc) (x : StatusCtx p) : StatusAcc := Id.run do
  let mut acc := acc
  let t := x.c.table
  let depth := t.nodes.size + 1
  let axioms := x.c.tbox.filter fun e => isUnsupportedAntecedent t depth e.1
  if axioms.isEmpty then return acc
  let unsupArr := (Array.range t.concepts.size).map fun k => isUnsupportedAntecedent t (k + 1) k
  let dualArr := t.concepts.map fun con => t.lookup con.dual
  let mut byKey : Array (Array (Nat × Nat)) := Array.replicate t.concepts.size #[]
  let mut keyless : Array (Nat × Nat) := #[]
  for (lhs, rhs) in axioms do
    match unsupConjKey t unsupArr depth lhs with
    | some key => byKey := byKey.modify key (·.push (lhs, rhs))
    | none => keyless := keyless.push (lhs, rhs)
  for v in [0:x.numNodes] do
    if x.alive acc v then
      let lab := x.labels v
      let isOpen := fun (e : Nat × Nat) => !lab.contains e.2 && !conjRefutedAt t unsupArr dualArr lab depth e.1
      acc := acc.markIf (keyless.any isOpen || (x.labelList v).any fun k => (byKey.getD k #[]).any isOpen) v 58
  return acc

/-- Tail-recursive backward propagation of a boolean node flag along `inn` (and optionally
    `nominalWatch`). Each node flips from `false` to `true` at most once. -/
def spreadFlag (inn : Array (Array (Nat × Nat))) (watch : Array (Array Nat))
    (useWatch : Bool) : Nat → List Nat → Array Bool → Array Bool
  | 0, _, flags => flags
  | _, [], flags => flags
  | fuel + 1, v :: rest, flags =>
    let (flags1, stack1) := (inn.getD v #[]).foldl (init := (flags, rest)) fun (fl, stk) (_, u) =>
      if !fl.getD u false then (fl.set! u true, u :: stk) else (fl, stk)
    let (flags2, stack2) := if useWatch then
      (watch.getD v #[]).foldl (init := (flags1, stack1)) fun (fl, stk) u =>
        if !fl.getD u false then (fl.set! u true, u :: stk) else (fl, stk)
    else (flags1, stack1)
    spreadFlag inn watch useWatch fuel stack2 flags2

/-- Saturation status (Tables 3–4): critical and tight nodes. Critical nodes make their predecessors critical, and
those that depend on their individuals. -/
def statusWithPaths (c : CoreTBox p) (ix : CoreTBox.Index) (paths : PathConsequences) (st : State)
    (treeExact : Bool := true) : Result :=
  let x := StatusCtx.build c ix st
  let n := x.numNodes
  let roles := CharRoles.build x
  let acc := StatusAcc.init n
    |>.findTight x
    |>.checkNodes x
    |>.checkCharacteristics x roles
    |>.checkData x
    |>.checkChains x paths treeExact
    |>.checkUnsupportedAxioms x
    |>.checkNominalEdges x roles
  let watch := acc.negNomWatch.fold (init := st.nominalWatch) fun w r vs => w.modify r (· ++ vs)
  let flagged := fun (flags : Array Bool) => (List.range n).filter (flags.getD · false)
  { state := st
    critical := spreadFlag st.inn watch true (n + 1) (flagged acc.crit) acc.crit
    tight := acc.tight
    nominalDependent := spreadFlag st.inn #[] false (n + 1) (flagged acc.nominalDependent) acc.nominalDependent
    reasons := acc.why
    openDisjunctions := acc.openDisj
    directReason := acc.rsn }

end Sabrina.OWL2.SatGraph
