import LapBipartiteAdjacencyBound

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- AutoGraphForge physical row 5022, for any adjacency eigenvalue
attaining the spectral radius in absolute value. -/
theorem row5022 {s a : ℝ}
    (adj : (G.adjMatrix ℝ).charpoly.IsRoot a)
    (lap : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤s)
    (lt : s<2*|a|) : ¬G.IsTree := by
  intro tr
  exact (not_le_of_gt lt) (bipartite_two_abs_adj_root_le_lap_bound G tr.isBipartite adj s lap)

#print axioms row5022
end LapComplement
