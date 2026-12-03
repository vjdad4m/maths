import PathLapPositive

open Finset Matrix Polynomial SimpleGraph PathLapMatrices PathLapSpectrum PathSineSpectrum
open scoped BigOperators

namespace PathLapLargest
set_option maxHeartbeats 2600000

theorem root_iff (n : ℕ) (a : ℝ) :
    ((pathGraph (n+1)).lapMatrix ℝ).charpoly.IsRoot a ↔ a=0 ∨ ∃ j : Fin n,a=lambda n j := by
  simp only [PathLapAllOrders.lap_charpoly,Polynomial.IsRoot,eval_mul,eval_X,mul_eq_zero,
    eval_prod,eval_sub,eval_C,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,sub_eq_zero]

theorem greatest (m : ℕ) :
    IsGreatest {a : ℝ | ((pathGraph ((m+1)+1)).lapMatrix ℝ).charpoly.IsRoot a}
      (lambda (m+1) (Fin.last m)) := by
  constructor
  · exact (root_iff _ _).mpr (.inr ⟨Fin.last m,rfl⟩)
  · intro a h
    obtain e|⟨j,e⟩ := (root_iff _ _).mp h
    · exact e.symm ▸ (PathLapPositive.lambda_bounds (Fin.last m)).1.le
    · rw [e]
      exact sub_le_sub_left ((eigen_anti (m+1)).antitone (Fin.le_last j)) 2

#print axioms root_iff
#print axioms greatest
end PathLapLargest
