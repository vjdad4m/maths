import LapNegativeAdjacencyBound
import BipartiteSpectralReflection

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bipartite_two_abs_adj_root_le_lap_bound (b : G.IsBipartite) {a : ℝ}
    (r : (G.adjMatrix ℝ).charpoly.IsRoot a)
    (s : ℝ) (bound : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤s) :
    2*|a|≤s := by
  obtain ⟨c⟩ := b
  by_cases h : 0≤a
  · have q := neg_two_adj_root_le_lap_bound G (bipartite_adj_root_neg G c r) s bound
    rw [abs_of_nonneg h]
    simpa only [neg_mul_neg] using q
  · have q := neg_two_adj_root_le_lap_bound G r s bound
    rw [abs_of_neg (lt_of_not_ge h)]
    simpa only [neg_mul,mul_neg] using q

#print axioms bipartite_two_abs_adj_root_le_lap_bound
end LapComplement
