import RegularAdjacencyRadius
import LapAdjacencyRadiusBound

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bipartite_regular_eq_radius (con : G.Connected) (bi : G.IsBipartite)
    {r s : ℝ} (ar : (G.adjMatrix ℝ).charpoly.IsRoot r)
    (am : ∀ a : ℝ,(G.adjMatrix ℝ).charpoly.IsRoot a → |a|≤|r|)
    (lm : IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} s) :
    (∃ d : ℕ,G.IsRegularOfDegree d) → s=2*|r| := by
  rintro ⟨d,reg⟩
  let : Nonempty V := con.nonempty
  have eq := regular_adj_radius_value G reg ar am
  have top : s≤2*(d:ℝ) := lap_root_le_two_degree_cap G d (fun i=>(reg i).le) lm.1
  have low : 2*|r|≤s := bipartite_two_abs_adj_root_le_lap_bound G bi ar s (fun a h=>lm.2 h)
  have up : s≤2*|r| := by rw [eq]; exact top
  exact up.antisymm low

#print axioms bipartite_regular_eq_radius
end LapComplement
