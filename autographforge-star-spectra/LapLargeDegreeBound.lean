import LapLargeRootForkOrDegree

open Matrix Polynomial SimpleGraph
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem four_degree_bound (c : V) (hc : 4≤G.degree c) (s : ℝ)
    (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) : (17:ℝ)/4≤s := by
  have hd : (4:ℝ)≤G.degree c := by exact_mod_cast hc
  have r := degree_succ_le_lap_bound G c (by omega) s bound
  linarith only [r,hd]

#print axioms four_degree_bound
end LapComplement
