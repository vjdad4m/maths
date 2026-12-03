import RealMatrixRayleighAttainment
import SignlessLaplacianEnergy

open Finset Matrix Polynomial
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem abs_bilinear_le_abs_mode (A : Matrix V V ℝ) (nn : ∀ i j,0≤A i j) (x : V→ℝ) :
    |x ⬝ᵥ (A.mulVec x)| ≤ (fun i=>|x i|) ⬝ᵥ (A.mulVec (fun i=>|x i|)) := by
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ Finset.univ).trans
  apply Finset.sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ Finset.univ).trans
  apply Finset.sum_le_sum
  intro j _
  simp [abs_mul,abs_of_nonneg (nn i j)]

theorem abs_mode_norm (x : V→ℝ) :
    (fun i=>|x i|) ⬝ᵥ (fun i=>|x i|)=x ⬝ᵥ x := by
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [←abs_mul,abs_of_nonneg (mul_self_nonneg _)]

theorem nonnegative_abs_root_le (A : Matrix V V ℝ) (hA : A.IsHermitian) (nn : ∀ i j,0≤A i j)
    (a r : ℝ) (ha : A.charpoly.IsRoot a) (ub : ∀ a : ℝ,A.charpoly.IsRoot a → a≤r) :
    |a|≤r := by
  obtain ⟨x,act,nx⟩ := (root_iff_nonzero_vector A a).mp ha
  have p := dot_self_pos_of_ne nx
  have s := abs_bilinear_le_abs_mode A nn x
  rw [act,dotProduct_smul] at s
  change |a*(x ⬝ᵥ x)|≤_ at s
  rw [abs_mul, abs_of_nonneg p.le] at s
  have top := rayleigh_bound A r hA ub (fun i=>|x i|)
  rw [abs_mode_norm] at top
  exact le_of_mul_le_mul_right (s.trans top) p

#print axioms nonnegative_abs_root_le
end LapComplement
