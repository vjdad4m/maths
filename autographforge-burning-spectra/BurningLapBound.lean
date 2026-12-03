import BurningHeight
import LapMaxDegreeSpectralBound

namespace BurningHeight
set_option maxRecDepth 1000
set_option maxHeartbeats 60000
set_option synthInstance.maxHeartbeats 5000
open Matrix Polynomial SimpleGraph
theorem lap_small_of_burning_large {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (d k : ℕ) (dmax : ∀ i,G.degree i≤d) (burn : k≤burningNumber G)
    (comparison : 2*(d:ℝ)<(5/6:ℝ)*(k:ℝ)) (a : ℝ)
    (ra : (G.lapMatrix ℝ).charpoly.IsRoot a) :
    a < (5/6:ℝ)*(burningNumber G:ℝ) := by
  have cap : a≤2*(d:ℝ) := LapComplement.lap_root_le_two_degree_cap G d dmax ra
  have B : (k:ℝ)≤(burningNumber G:ℝ) := Nat.cast_le.mpr burn
  have C : (0:ℝ)≤5/6 := by positivity
  exact cap.trans_lt (comparison.trans_le (mul_le_mul_of_nonneg_left B C))
end BurningHeight
