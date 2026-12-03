import StarCoordinates
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Finset Matrix SimpleGraph StarCoordinates Polynomial
open scoped BigOperators

namespace StarMatrixPolynomials
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

noncomputable def leftA (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, (m:ℝ)+1; 1, 0]

theorem adj_conj (m : ℕ) :
    (coordinates m).conj ((graph m).adjMatrix ℝ).toLin'=
      (leftA m).toLin'.prodMap (0 : Module.End ℝ (Fin m→ℝ)) := by
  apply LinearMap.ext
  intro q
  obtain ⟨f,rfl⟩ := (coordinates m).surjective q
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  change splitFn (((graph m).adjMatrix ℝ).mulVec f)=
    ((leftA m).mulVec (splitFn f).1,0)
  rw [adjacency_coordinates]
  apply Prod.ext
  · funext j
    fin_cases j <;> simp [leftA,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · rfl

theorem adjacency_charpoly (m : ℕ) :
    ((graph m).adjMatrix ℝ).charpoly=(X^2-C ((m:ℝ)+1))*X^m := by
  rw [←Matrix.charpoly_toLin',←(coordinates m).charpoly_conj,adj_conj,LinearMap.charpoly_prodMap]
  rw [LinearMap.charpoly_zero,Matrix.charpoly_toLin',Matrix.charpoly_fin_two]
  simp [leftA,Matrix.trace,Fin.sum_univ_two,Matrix.det_fin_two]
  ring


#print axioms adjacency_charpoly
end StarMatrixPolynomials
