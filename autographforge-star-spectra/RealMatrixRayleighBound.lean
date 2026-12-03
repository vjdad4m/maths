import LapAlgebraicMultiplicity
import CharpolyScalarReflect

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A bound on all characteristic roots of a real symmetric matrix
bounds every Rayleigh numerator. -/
theorem rayleigh_bound (A : Matrix V V ℝ) (s : ℝ) (hA : A.IsHermitian)
    (bound : ∀ a : ℝ, A.charpoly.IsRoot a → a≤s) (x : V→ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ s*(x ⬝ᵥ x) := by
  let B := Matrix.scalar V s - A
  have ps : B.PosSemidef := by
    refine posSemidef_iff_isHermitian_and_spectrum_nonneg.mpr ⟨?_,?_⟩
    · have diag : (Matrix.scalar V s).IsHermitian :=
        isHermitian_diagonal_iff.mpr (fun _ => star_trivial s)
      exact diag.sub hA
    · intro a ha
      have root := Matrix.mem_spectrum_iff_isRoot_charpoly.mp ha
      change B.charpoly.eval a=0 at root
      rw [show B = Matrix.scalar V s-A from rfl,CharpolyScalarReflect.reflect] at root
      simp only [eval_mul,eval_pow,eval_neg,eval_one,eval_comp,eval_sub,eval_C,eval_X] at root
      have r : A.charpoly.IsRoot (s-a) := (mul_eq_zero.mp root).resolve_left (pow_ne_zero _ (by norm_num))
      have c := bound _ r
      change 0≤a
      linarith
  have q := ps.dotProduct_mulVec_nonneg x
  simp only [star_trivial,B,Matrix.sub_mulVec,dotProduct_sub] at q
  have e : (Matrix.scalar V s).mulVec x=s • x := by
    ext1 i
    rw [Matrix.scalar_apply,Matrix.mulVec_diagonal]
    rfl
  rw [e,dotProduct_smul] at q
  exact sub_nonneg.mp q

end LapComplement
