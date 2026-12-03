import PathLapSpectrum

open Finset Matrix Polynomial SimpleGraph PathLapMatrices PathLapSpectrum PathSineSpectrum
open scoped BigOperators

namespace PathLapAllOrders
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false

theorem lap_charpoly (n : ℕ) :
    ((pathGraph (n+1)).lapMatrix ℝ).charpoly =
      X * ∏ j : Fin n, (X-C (lambda n j)) := by
  by_cases big : 2≤n
  · exact PathLapSpectrum.lap_charpoly big
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
  · rw [lap_charpoly_edge]
    simp
  · rw [lap_charpoly_edge,Fin.prod_univ_one]
    have val : lambda 1 (0:Fin 1)=2 := by
      norm_num [lambda,eigen,theta,Real.cos_pi_div_two]
    rw [val]
    congr 1
    simp only [Matrix.charpoly,Matrix.charmatrix,Matrix.det_fin_one,Matrix.sub_apply,
      Matrix.scalar_apply,Matrix.diagonal_apply,if_true,RingHom.mapMatrix_apply,
      Matrix.map_apply,adjMatrix_apply,loopless,if_false,sub_zero]
    simp [pathGraph_adj]

#print axioms lap_charpoly
end PathLapAllOrders
