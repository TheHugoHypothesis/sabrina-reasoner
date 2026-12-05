import Sabrina.Kernel.LocalModelCheck

/-! # Grafting a local model onto a saturation state

`graftStateWithNodeOf` stacks a local model (`LocalGraph`) onto a saturation state. The coupled procedures certify
the grafted state with `certLocalCertCtx` and use the lemmas here (labels of existing nodes are
unchanged), so this code is part of the trusted base: it was moved out of the untrusted
`Engines/Coupled/Search.lean` when `scripts/check_trust.py` flagged the dependency.
-/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-- Stack a certified shared `LocalGraph` `g` onto `(st, crit)` in O(|st| + |g|) time, updating
    `nodeOf` so newly resolved critical concepts point to their active node `st.rep.size + u`.
    The caller still certifies the resulting `(st1, crit1)` with `certLocalCertCtx`; the lemmas
    below (old nodes keep their labels) are what the coupled procedures need about it, which is why
    the graft lives in the Kernel rather than in the untrusted search. -/
def graftStateWithNodeOf (st : State) (crit : Array Bool) (g : LocalGraph) :
    State × Array Bool :=
  let n := st.rep.size
  let m := g.rep.size
  let (inn, crit1, no) := Id.run do
    let mut inn : Array (Array (Nat × Nat)) := st.inn ++ Array.replicate m #[]
    for u in [0:m] do
      for e in g.out.getD u #[] do
        let tgt := resolveTarget n e.target
        if tgt < inn.size then
          inn := inn.modify tgt (·.push (e.role, n + u))
    let mut crit1 := crit ++ Array.replicate m false
    for (r, _) in g.nomOverrides do
      if r < crit1.size then crit1 := crit1.set! r true
    for v in g.nomDeact do
      if v < crit1.size then crit1 := crit1.set! v true
    let mut no := graftNodeOf st g
    for u in [0:m] do
      let k := g.rep.getD u 0
      let replace := match no[k]? with
        | none => true
        | some v => v ≥ n || crit1.getD v true || st.clashed.getD v true
      if replace then
        no := no.insert k (n + u)
    return (inn, crit1, no)
  ({ st with
    rep := st.rep ++ g.rep
    nodeOf := no
    labels := st.labels ++ g.labels
    labelList := st.labelList ++ g.labelList
    out := st.out ++ g.out.map (·.map (toWitnessEdge n))
    inn := inn
    loops := st.loops ++ g.loops
    clashed := st.clashed ++ Array.replicate m false }, crit1)

theorem graftStateWithNodeOf_labels_lt (st : State) (crit : Array Bool) (g : LocalGraph)
    (hlabS : st.labels.size = st.rep.size) {v : Nat} (hv : v < st.rep.size) :
    (graftStateWithNodeOf st crit g).1.labels.getD v {} = st.labels.getD v {} := by
  unfold graftStateWithNodeOf
  dsimp only
  have hv1 : v < st.labels.size := hlabS.symm ▸ hv
  have hv2 : v < (st.labels ++ g.labels).size := by simp; omega
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hv2, Array.getElem?_eq_getElem hv1]
  simp [Array.getElem_append_left hv1]

theorem graftStateWithNodeOf_labelList_lt (st : State) (crit : Array Bool) (g : LocalGraph)
    (hllS : st.labelList.size = st.rep.size) {v : Nat} (hv : v < st.rep.size) :
    (graftStateWithNodeOf st crit g).1.labelList.getD v #[] = st.labelList.getD v #[] := by
  unfold graftStateWithNodeOf
  dsimp only
  have hv1 : v < st.labelList.size := hllS.symm ▸ hv
  have hv2 : v < (st.labelList ++ g.labelList).size := by simp; omega
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hv2, Array.getElem?_eq_getElem hv1]
  simp [Array.getElem_append_left hv1]

theorem graftStateWithNodeOf_rep_size_le (st : State) (crit : Array Bool) (g : LocalGraph) :
    st.rep.size ≤ (graftStateWithNodeOf st crit g).1.rep.size := by
  unfold graftStateWithNodeOf
  simp

end Sabrina.OWL2.SatGraph.Coupled
