import BurningObstructionTail
import PlanarTheorem
import BurningLapBound

namespace BurningObstructionTail
set_option maxRecDepth 1000
set_option maxHeartbeats 90000
set_option synthInstance.maxHeartbeats 5000
open Finset SimpleGraph CubicAttachment BurningHeight Matrix Polynomial

theorem lap_lt_burning_bound (a : ℝ) (ra : (graph.lapMatrix ℝ).charpoly.IsRoot a) :
    a < (5/6:ℝ)*(burningNumber graph:ℝ) := by
  exact lap_small_of_burning_large graph 4 11 degree_cap burning_gt_ten (by norm_num) a ra


def coreEmbedding : K.G ↪g graph :=
  ⟨⟨c,Sum.inl_injective⟩,Iff.rfl⟩

theorem no_straight_line_drawing : ¬ PlanarTheorem.HasIndependentEdgeDrawing graph :=
  fun p => (PlanarTheorem.geometric_exclusion p).false coreEmbedding

theorem row5020_counterexample :
    graph.Connected ∧ ¬graph.maxDegree≤3 ∧
      ∀ a : ℝ,(graph.lapMatrix ℝ).charpoly.IsRoot a → a < (5/6:ℝ)*(burningNumber graph:ℝ) :=
  ⟨connected,not_subcubic,lap_lt_burning_bound⟩

/-- This also refutes row 5019 for any choice of planarity predicate. -/
theorem row5019_counterexample (planar : Prop) :
    graph.Connected ∧ ¬(planar ∧ graph.maxDegree≤3) ∧
      ∀ a : ℝ,(graph.lapMatrix ℝ).charpoly.IsRoot a → a < (5/6:ℝ)*(burningNumber graph:ℝ) :=
  ⟨connected,fun h => not_subcubic h.2,lap_lt_burning_bound⟩

/-- A stronger exclusion than straight-line planarity requires a separate
bridge to arbitrary embedded arcs (e.g. Fáry's theorem or Kuratowski). -/
theorem row5018_straight_line_counterexample :
    graph.Connected ∧ ¬PlanarTheorem.HasIndependentEdgeDrawing graph ∧
      ∀ a : ℝ,(graph.lapMatrix ℝ).charpoly.IsRoot a → a < (5/6:ℝ)*(burningNumber graph:ℝ) :=
  ⟨connected,no_straight_line_drawing,lap_lt_burning_bound⟩

#print axioms row5018_straight_line_counterexample
#print axioms row5019_counterexample
#print axioms row5020_counterexample
end BurningObstructionTail
