import BurningPrismResidue
import LapMaxDegreeSpectralBound

namespace BurningPrism
open Matrix Polynomial SimpleGraph
set_option maxHeartbeats 130000
set_option maxRecDepth 1500
set_option synthInstance.maxHeartbeats 5000

theorem row5033_counterexample :
    graph.Connected ∧ ¬ClawFreeTree.ClawFree graph ∧
    CubicResidue.Replay (degreeMultiset graph) 112 ∧
    ∀ a : ℝ,(graph.lapMatrix ℝ).charpoly.IsRoot a →
      a ≤ (1/15:ℝ)*(112:ℝ)+44/15 := by
  refine ⟨connected,not_clawFree,residue_replay,fun a ra => ?_⟩
  have cap : a≤2*(3:ℝ) :=
    LapComplement.lap_root_le_two_degree_cap graph 3 (fun v => (cubic v).le) ra
  exact cap.trans (by norm_num)

#print axioms row5033_counterexample
end BurningPrism
