import SignlessConnectedEquality
import BipartiteSpectralReflection

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bipartite_radius_eq_regular (con : G.Connected) (bi : G.IsBipartite)
    {r s : ℝ} (ar : (G.adjMatrix ℝ).charpoly.IsRoot r)
    (lm : IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} s) :
    s=2*|r| → ∃ d : ℕ,G.IsRegularOfDegree d := by
  intro eq
  obtain ⟨col⟩ := bi
  have root : (G.adjMatrix ℝ).charpoly.IsRoot (-|r|) := by
    by_cases h : 0≤r
    · rw [abs_of_nonneg h]
      exact bipartite_adj_root_neg G col ar
    · rw [abs_of_neg (lt_of_not_ge h),neg_neg]
      exact ar
  have upper (a : ℝ) (ha : (G.lapMatrix ℝ).charpoly.IsRoot a) : a≤ -2*(-|r|) := by
    rw [neg_mul_neg,←eq]
    exact lm.2 ha
  obtain ⟨d,reg,_⟩ := connected_lap_bound_eq_neg_two_adj_root G con root upper
  exact ⟨d,reg⟩
#print axioms bipartite_radius_eq_regular
end LapComplement
