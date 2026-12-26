import Sabrina.Engines.Coupled.Step.Basic

/-! Forced consequences of unsupported and role-absorbed TBox axioms (priority 0.5). -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Forced unit `.max` `unsupTBox` propagation and contrapositive unit propagation
for supported conjunctive TBox axioms (`A ⊓ B ⊑ C` with `¬C` and `A` present -> `¬B`).
Indexed via `negRhsList[u]` so nodes without `¬rhs` labels do O(1) work. -/
def forcedAntecedents (c : CoreTBox p) (sctx : CoupledSearchCtx) (s0 : SatState)
    (repairFuel rem : Nat) : Phase := Id.run do
  let mut s := s0
  let t := c.table
  let m := s.rep.size
  if !sctx.unsupByNegRhs.isEmpty || !sctx.unsupAllByNegFiller.isEmpty ||
     !sctx.tboxAllByNegFiller.isEmpty || !sctx.tboxConjByNegRhs.isEmpty then
    let mut p05Adds : Array (Nat × Nat) := #[]
    let mut pos1 := s.loOf 0
    for _ in [pos1:m] do
      let u := s.nextDirty 0 pos1 (min m (s.hiOf 0))
      if u ≥ min m (s.hiOf 0) then break
      pos1 := u + 1
      if (s.mergedInto.getD u none).isSome || (s.nodeDirty.getD u 31 &&& 1) == 0 then continue
      let nrs := s.negRhsList.getD u #[]
      if !nrs.isEmpty then
        let lab := s.labels[u]!
        for nr in nrs do
          for (lhs, rhs) in sctx.unsupByNegRhs.getD nr #[] do
            if !lab.contains rhs && !checkUnsupRefuted c sctx lab (t.nodes.size + 1) lhs then
              let duals := collectUnsupDuals c sctx (t.nodes.size + 1) lhs
              if duals.size == 0 then
                return .done (.clashed, rem)
              else if duals.size == 1 then
                p05Adds := p05Adds.push (u, duals[0]!)
          -- Role-absorbed supported TBox (`lhs ⊑ ∀ρ.g`) contrapositive when `u` carries `¬g`:
          for (lhs, ρ) in sctx.tboxAllByNegFiller.getD nr #[] do
            if let some nl := sctx.dualOf.getD lhs none then
              if (s.loops[u]!).contains ρ && !lab.contains nl then
                p05Adds := p05Adds.push (u, nl)
              for e in s.out[u]! do
                if let .localNode w := e.target then
                  if w < m && (s.mergedInto.getD w none).isNone &&
                      (sctx.ix.superRoles.getD (sctx.ix.inverse.getD e.role e.role) #[]).contains ρ &&
                      !(s.labels[w]!).contains nl then
                    p05Adds := p05Adds.push (w, nl)
              for (rIn, w) in s.inn[u]! do
                if w < m && (s.mergedInto.getD w none).isNone &&
                    (sctx.ix.superRoles.getD rIn #[]).contains ρ &&
                    !(s.labels[w]!).contains nl then
                  p05Adds := p05Adds.push (w, nl)
          -- Role-absorbed `unsupTBox` (`lhs ⊑ ∀ρ.g`) blocked at a neighbor `w` when `u` carries `¬g`:
          for (lhs, rhs, ρ) in sctx.unsupAllByNegFiller.getD nr #[] do
            let checkTarget := fun (w : Nat) => Id.run do
              if w ≥ m || (s.mergedInto.getD w none).isSome then return (none : Option (Option Nat))
              let labW := s.labels[w]!
              if !labW.contains rhs && !checkUnsupRefuted c sctx labW (t.nodes.size + 1) lhs then
                let duals := collectUnsupDuals c sctx (t.nodes.size + 1) lhs
                if duals.size == 0 then return some none
                else if duals.size == 1 then
                  if let .max .. := t.nodes.getD duals[0]! .top then
                    return some (some duals[0]!)
              return none
            if (s.loops[u]!).contains ρ then
              match checkTarget u with
              | some none => return .done (.clashed, rem)
              | some (some dk) => p05Adds := p05Adds.push (u, dk)
              | none => pure ()
            for e in s.out[u]! do
              if let .localNode w := e.target then
                if (sctx.ix.superRoles.getD (sctx.ix.inverse.getD e.role e.role) #[]).contains ρ then
                  match checkTarget w with
                  | some none => return .done (.clashed, rem)
                  | some (some dk) => p05Adds := p05Adds.push (w, dk)
                  | none => pure ()
            for (rIn, w) in s.inn[u]! do
              if (sctx.ix.superRoles.getD rIn #[]).contains ρ then
                match checkTarget w with
                | some none => return .done (.clashed, rem)
                | some (some dk) => p05Adds := p05Adds.push (w, dk)
                | none => pure ()
          for (rhs, lvs) in sctx.conjAxioms nr s.labelList[u]! do
            if !lab.contains rhs then
              let mut missCnt := 0
              let mut missK := 0
              for k in lvs do
                if !lab.contains k then
                  missCnt := missCnt + 1
                  missK := k
                  if missCnt ≥ 2 then break
              if missCnt == 0 then
                return .done (.clashed, rem)
              else if missCnt == 1 then
                if let some nk := sctx.dualOf.getD missK none then
                  if !lab.contains nk then
                    p05Adds := p05Adds.push (u, nk)
      if p05Adds.isEmpty && u < s.nodeDirty.size then
        s := { s with nodeDirty := s.nodeDirty.set! u (s.nodeDirty[u]! &&& 30) }
    if !p05Adds.isEmpty then
      for (w, k) in p05Adds do
        s := s.addLabel c sctx w k
        if s.clashed then return .done (.clashed, rem)
      return .done (.tail s repairFuel, rem)
  return .next s rem

end Sabrina.OWL2.SatGraph.Coupled
