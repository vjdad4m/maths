import RealMatrixRayleighBound
import Mathlib.Analysis.Matrix.Order

open Matrix
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At a certified spectral upper bound, equality of a Rayleigh numerator
forces the tested vector to be an eigenvector. -/
theorem rayleigh_attains_upper (A : Matrix V V ℝ) (s : ℝ) (sym : A.IsHermitian)
    (bound : ∀ a : ℝ,A.charpoly.IsRoot a → a≤s) (x : V→ℝ)
    (hit : x ⬝ᵥ (A.mulVec x)=s*(x ⬝ᵥ x)) :
    A.mulVec x=s • x := by
  let B := Matrix.scalar V s - A
  have sm (v : V→ℝ) : (Matrix.scalar V s).mulVec v = s • v := by
    funext i
    rw [Matrix.scalar_apply,Matrix.mulVec_diagonal]
    rfl
  have bs : B.IsHermitian := by
    exact (isHermitian_diagonal_iff.mpr (fun _=>star_trivial s)).sub sym
  have ps : B.PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg bs
    intro w
    have q := rayleigh_bound A s sym bound w
    simp only [star_trivial,B,sub_mulVec,dotProduct_sub,sm,dotProduct_smul,smul_eq_mul]
    exact sub_nonneg.mpr q
  have z : star x ⬝ᵥ (B.mulVec x)=0 := by
    simp only [star_trivial,B,sub_mulVec,dotProduct_sub,sm,dotProduct_smul,smul_eq_mul,hit,sub_self]
  have v := (ps.dotProduct_mulVec_zero_iff x).mp z
  change (Matrix.scalar V s-A).mulVec x=0 at v
  rw [sub_mulVec,sm] at v
  exact (sub_eq_zero.mp v).symm

#print axioms rayleigh_attains_upper
end LapComplement
