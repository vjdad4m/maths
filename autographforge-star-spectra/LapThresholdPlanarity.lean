import LowDegreePlacementSupport
import LapLargestRoot

open Matrix Polynomial SimpleGraph
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def lowDegreeCyclicLayout (cap : ∀ a,G.degree a≤2) : CyclicBandLayout G where
  x := lowDegreeX G cap
  band := lowDegreeBand G
  stride := Fintype.card V+1
  injective := low_degree_x_injective G cap
  lower v := (low_degree_x_bounds G cap v).1
  upper v := (low_degree_x_bounds G cap v).2
  edgeBand := low_degree_same_band G
  supports := low_degree_supports G cap

theorem planar_of_degree_at_most_two (cap : ∀ a,G.degree a≤2) : Planar G :=
  (lowDegreeCyclicLayout G cap).planar

/-- All Laplacian roots below four force a crossing-free straight-line drawing. -/
theorem planar_of_lap_lt_four
    (h : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a<4) : Planar G :=
  planar_of_degree_at_most_two G (degree_le_two_of_lap_lt_four G h)

#print axioms planar_of_lap_lt_four
end LapComplement
