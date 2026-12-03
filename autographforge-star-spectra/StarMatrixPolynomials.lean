import StarAdjCharpoly
import StarLapAction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Finset Matrix SimpleGraph StarCoordinates Polynomial
open scoped BigOperators

namespace StarMatrixPolynomials
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

noncomputable def leftL (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(m:ℝ)+1, -((m:ℝ)+1); -1, 1]

theorem lap_conj (m : ℕ) :
    (coordinates m).conj (starLap m).toLin'=
      (leftL m).toLin'.prodMap (1 : Module.End ℝ (Fin m→ℝ)) := by
  apply LinearMap.ext
  intro q
  obtain ⟨f,rfl⟩ := (coordinates m).surjective q
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  change splitFn ((starLap m).mulVec f)=
    ((leftL m).mulVec (splitFn f).1,(splitFn f).2)
  rw [lap_coordinates]
  apply Prod.ext
  · funext j
    fin_cases j <;> simp [leftL,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring
  · rfl

theorem laplacian_charpoly (m : ℕ) :
    (starLap m).charpoly=X*(X-C ((m:ℝ)+2))*(X-1)^m := by
  rw [←Matrix.charpoly_toLin',←(coordinates m).charpoly_conj,lap_conj,LinearMap.charpoly_prodMap]
  rw [LinearMap.charpoly_one,Matrix.charpoly_toLin',Matrix.charpoly_fin_two]
  simp [leftL,Matrix.trace,Fin.sum_univ_two,Matrix.det_fin_two]
  simp only [Polynomial.C_ofNat]
  ring_nf
  simp

#print axioms laplacian_charpoly
end StarMatrixPolynomials
