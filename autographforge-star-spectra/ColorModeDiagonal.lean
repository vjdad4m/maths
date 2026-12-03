import ColorModeAdjacency

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem colorVector_norm_sum {k : ℕ} (c : V→Fin k) (x : V→ℝ) :
    (∑ i,colorVector c x i ⬝ᵥ colorVector c x i) =
      (k:ℝ)*((k:ℝ)-1)*(x ⬝ᵥ x) := by
  simp only [dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [colorVector_pair_sum,if_pos rfl]

theorem colorVector_degree_sum {k : ℕ} (c : V→Fin k) (x : V→ℝ) :
    (∑ i,colorVector c x i ⬝ᵥ ((G.degMatrix ℝ).mulVec (colorVector c x i))) =
      (k:ℝ)*((k:ℝ)-1)*(x ⬝ᵥ ((G.degMatrix ℝ).mulVec x)) := by
  simp only [dotProduct_mulVec_degMatrix,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp only [mul_assoc,←Finset.mul_sum]
  rw [colorVector_pair_sum,if_pos rfl]
  ring

end LapComplement
