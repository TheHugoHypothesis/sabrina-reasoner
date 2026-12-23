import Sabrina.Kernel.SaturationGraft
import Proofs.Kernel.LocalModelCheck.Graph
import Proofs.Kernel.LocalModelCheck.CertCtx
import Proofs.Kernel.LocalModelCheck.Checker
import Proofs.Kernel.LocalModelCheck.SoundnessHelpers
import Proofs.Kernel.LocalModelCheck.Soundness

/-! Proofs about `Sabrina.Kernel.SaturationGraft`. -/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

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
