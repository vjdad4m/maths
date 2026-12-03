import BipartiteSpectralEquality
import RegularTreeOrderBound

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem tree_lap_strictly_greater_than_twice_radius (tr : G.IsTree) (size : 3≤Fintype.card V)
    {r s : ℝ} (ar : (G.adjMatrix ℝ).charpoly.IsRoot r)
    (am : ∀ a : ℝ,(G.adjMatrix ℝ).charpoly.IsRoot a → |a|≤|r|)
    (lm : IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} s) :
    2*|r|<s := by
  have le := bipartite_two_abs_adj_root_le_lap_bound G tr.isBipartite ar s (fun a h=>lm.2 h)
  refine lt_of_le_of_ne le (fun eq=>?_ )
  obtain ⟨d,reg⟩ :=
    (bipartite_lap_eq_twice_radius_iff G tr.connected tr.isBipartite ar am lm).mp eq.symm
  have card := regular_tree_card_le_two G tr reg
  omega

#print axioms tree_lap_strictly_greater_than_twice_radius
end LapComplement
