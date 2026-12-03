import BurningPrismHeight
import BurningLapBound

namespace BurningPrism
open Finset SimpleGraph BurningHeight
set_option maxHeartbeats 150000

open Matrix Polynomial

theorem row5021_counterexample : graph.Connected ∧ graph.IsRegularOfDegree 3 ∧
    ∀ a : ℝ,(graph.lapMatrix ℝ).charpoly.IsRoot a → a < (5/6:ℝ)*(burningNumber graph:ℝ) := by
  refine ⟨connected,cubic,fun a ra => ?_⟩
  exact lap_small_of_burning_large graph 3 8 (fun v => (cubic v).le)
    burning_gt_seven (by norm_num) a ra

#print axioms row5021_counterexample
end BurningPrism
