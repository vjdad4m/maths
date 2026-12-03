import BipartiteTwoModeScalar
import RealMatrixRayleighAttainment

open Matrix Polynomial
namespace LapComplement
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At equality of the two-mode estimate, the maximizing combination is
an eigenvector of the full matrix, not just of the compression. -/
theorem two_mode_maximizer (A : Matrix V V ℝ) (x y : V→ℝ) (d a b : ℝ)
    (as : A.IsHermitian) (nx : x ⬝ᵥ x=1) (ny : y ⬝ᵥ y=1)
    (orth : x ⬝ᵥ y=0) (orth' : y ⬝ᵥ x=0)
    (xx : x ⬝ᵥ (A.mulVec x)=d-a) (yy : y ⬝ᵥ (A.mulVec y)=d+a)
    (xy : x ⬝ᵥ (A.mulVec y)=b) (yx : y ⬝ᵥ (A.mulVec x)=b)
    (bound : ∀ t : ℝ, A.charpoly.IsRoot t → t≤d+Real.sqrt (a^2+b^2)) :
    let k := Real.sqrt (a^2+b^2)
    let z := b • x + (k+a) • y
    A.mulVec z=(d+k) • z := by
  let k := Real.sqrt (a^2+b^2)
  change A.mulVec (b • x + (k+a) • y)=(d+k) • (b • x + (k+a) • y)
  apply rayleigh_attains_upper _ _ as bound
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
  simp only [dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,
     xx,yy,xy,yx,nx,ny,orth,orth',smul_eq_mul]
  have kk : k^2=a^2+b^2 := Real.sq_sqrt (by positivity)
  linear_combination -(k+a)*kk

#print axioms two_mode_maximizer
end LapComplement
