import BipartiteEqualityForward
import BipartiteEqualityReverse

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bipartite_lap_eq_twice_radius_iff (con : G.Connected) (bi : G.IsBipartite)
    {r s : ℝ} (ar : (G.adjMatrix ℝ).charpoly.IsRoot r)
    (am : ∀ a : ℝ,(G.adjMatrix ℝ).charpoly.IsRoot a → |a|≤|r|)
    (lm : IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} s) :
    s=2*|r| ↔ ∃ d : ℕ,G.IsRegularOfDegree d := by
  exact ⟨bipartite_radius_eq_regular G con bi ar lm,bipartite_regular_eq_radius G con bi ar am lm⟩

#print axioms bipartite_lap_eq_twice_radius_iff
end LapComplement
