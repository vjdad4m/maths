import PathLapAllOrders
import Mathlib.Algebra.Polynomial.RingDivision

open Finset Matrix Polynomial SimpleGraph PathLapMatrices PathLapSpectrum PathSineSpectrum
open scoped BigOperators

namespace PathLapPositive
set_option maxHeartbeats 2600000

theorem lambda_bounds {n : ℕ} (j : Fin n) : 0<lambda n j ∧ lambda n j<4 := by
  have hp := Real.pi_pos
  have h0 := theta_pos n j
  have h1 := theta_lt_pi n j
  have p : theta n j ∈ Set.Icc 0 Real.pi := ⟨h0.le,h1.le⟩
  have c0 := Real.strictAntiOn_cos (show (0:ℝ)∈Set.Icc 0 Real.pi from ⟨le_refl _,hp.le⟩) p h0
  have c1 := Real.strictAntiOn_cos p (show Real.pi∈Set.Icc 0 Real.pi from ⟨hp.le,le_refl _⟩) h1
  rw [Real.cos_zero] at c0
  rw [Real.cos_pi] at c1
  unfold lambda eigen
  constructor <;> linarith

theorem zero_multiplicity (n : ℕ) :
    ((pathGraph (n+1)).lapMatrix ℝ).charpoly.rootMultiplicity 0=1 := by
  let Q : ℝ[X] := ∏ j : Fin n, (X-C (lambda n j))
  have h : Q.eval 0≠0 := by
    unfold Q
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    simp [ne_of_gt (lambda_bounds j).1]
  have nz : Q≠0 := fun e=>h (by rw [e,eval_zero])
  have size : Q.rootMultiplicity 0=0 := rootMultiplicity_eq_zero h
  rw [PathLapAllOrders.lap_charpoly]
  change (X*Q).rootMultiplicity 0=1
  have m := rootMultiplicity_mul_X_sub_C_pow (a:=(0:ℝ)) (n:=1) nz
  simpa [size,mul_comm] using m

#print axioms lambda_bounds
#print axioms zero_multiplicity
end PathLapPositive
