import CographDiameterMatching
import MatchingTreePSD

namespace MaximumMatchingAugment.PeripheralDegreeRows
open SimpleGraph MatchingTotal

theorem row5218 {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (h : m+7≤4*AutoGraphForge373.psd G) : ¬G.IsTree := by
  intro t
  rw [AutoGraphForge373.tree_psd_one G t] at h
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem row5226 (h : 2*G.minDegree<G.diam) : ¬StarCographIso.P4Free G := by
  intro cg
  have pos : G.diam≠0 := by omega
  have conn : G.Connected := Classical.byContradiction fun c=>pos (G.diam_eq_zero_of_not_connected c)
  let _ : Nontrivial V := G.nontrivial_of_diam_ne_zero pos
  have deg := conn.preconnected.minDegree_pos_of_nontrivial
  have d := StarCographIso.diameter_le_two conn cg
  omega

#print axioms row5218
#print axioms row5226
end MaximumMatchingAugment.PeripheralDegreeRows
