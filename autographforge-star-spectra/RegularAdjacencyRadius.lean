import RegularAdjRoot
import LapMaxDegreeSpectralBound

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem regular_adj_radius_value [Nonempty V] {d : ℕ} (reg : G.IsRegularOfDegree d) {r : ℝ}
    (ar : (G.adjMatrix ℝ).charpoly.IsRoot r)
    (am : ∀ a : ℝ,(G.adjMatrix ℝ).charpoly.IsRoot a → |a|≤|r|) :
    |r|=(d:ℝ) := by
  have a1 := adjacency_abs_le_degree_cap G d (fun i=>(reg i).le) ar
  have a2 := am _ (regular_degree_is_adj_root G reg)
  rw [abs_of_nonneg (by positivity : 0≤(d:ℝ))] at a2
  exact a1.antisymm a2

#print axioms regular_adj_radius_value
end LapComplement
