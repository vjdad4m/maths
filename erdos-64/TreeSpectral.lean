import Mathlib.LinearAlgebra.Matrix.Spectrum
import TreeProfiles

/-!
# Finite spectral quadrature for the three-term recurrence
-/
namespace Erdos64.Tree
open Finset Matrix
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem quadrature (T : Matrix I I ℝ) (sym : Tᵀ = T)
    (u : ℕ → I → ℝ) (L : ℕ) (first : u 1 = T *ᵥ u 0)
    (recurr : ∀ n, n+2 ≤ L → u (n+2) =
      (3/2:ℝ) • (T *ᵥ u (n+1)) - (1/2:ℝ) • u n) :
    ∃ (w z : I → ℝ), (∀ i, 0 ≤ w i) ∧
      ∀ n ≤ L, u 0 ⬝ᵥ u n = ∑ i, w i * Q (z i) n := by
  have herm : T.IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,sym]
  let e := WithLp.equiv 2 (I → ℝ)
  let v (i : I) := e (herm.eigenvectorBasis i)
  let z := herm.eigenvalues
  have eig (i : I) (x : I → ℝ) : v i ⬝ᵥ (T *ᵥ x) = z i * (v i ⬝ᵥ x) := by
    have hh : T *ᵥ v i = z i • v i := herm.mulVec_eigenvectorBasis i
    rw [dotProduct_mulVec,← mulVec_transpose,sym,hh,smul_dotProduct,smul_eq_mul]
  have proj (i : I) (n : ℕ) (hn : n ≤ L) :
      v i ⬝ᵥ u n = (v i ⬝ᵥ u 0) * Q (z i) n := by
    induction n using Nat.twoStepInduction with
    | zero => simp [Q]
    | one => rw [first,eig,Q,mul_comm]
    | more n h k =>
      rw [recurr n hn,dotProduct_sub,dotProduct_smul,dotProduct_smul,
        smul_eq_mul,smul_eq_mul,eig,h (by omega),k (by omega),Q]
      ring
  have parseval (x y : I → ℝ) :
      ∑ i, (v i ⬝ᵥ x) * (v i ⬝ᵥ y) = x ⬝ᵥ y := by
    have hh := herm.eigenvectorBasis.sum_inner_mul_inner (e.symm x) (e.symm y)
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at hh
    change ∑ i, (v i ⬝ᵥ e (e.symm x)) * (e (e.symm y) ⬝ᵥ v i) =
      e (e.symm y) ⬝ᵥ e (e.symm x) at hh
    simp only [Equiv.apply_symm_apply] at hh
    rw [dotProduct_comm,← hh]
    exact sum_congr rfl fun i _ => by rw [dotProduct_comm y]
  refine ⟨fun i => (v i ⬝ᵥ u 0)^2,z,fun _ => sq_nonneg _,?_⟩
  intro n hn
  rw [← parseval]
  apply sum_congr rfl
  intro i _
  conv_lhs => rhs; rw [proj i n hn]
  ring

theorem of_quadrature (L : ℕ) (r : ℕ → ℝ) (mass q : ℝ)
    (hm : 0 ≤ mass) (hq : 0 < q) (zero : r 0 = 1) (T : Matrix I I ℝ) (sym : Tᵀ = T)
    (u : ℕ → I → ℝ) (first : u 1 = T *ᵥ u 0)
    (recurr : ∀ n, n+2 ≤ L → u (n+2) = (3/2:ℝ) • (T *ᵥ u (n+1)) - (1/2:ℝ) • u n)
    (corr : ∀ n ≤ L, u 0 ⬝ᵥ u n = q*(r n-mass)) :
    Moments L r mass := by
  obtain ⟨w,z,hw,h⟩ := quadrature T sym u L first recurr
  let e := (Fintype.equivFin I).symm
  let a := fun i => w (e i) / q
  have nn (i) : 0 ≤ a i := div_nonneg (hw _) hq.le
  have eq (n : ℕ) (hn : n ≤ L) :
      r n = mass + ∑ i, a i * Q (z (e i)) n := by
    have hh := h n hn
    rw [corr n hn,← e.sum_comp (fun j => w j * Q (z j) n)] at hh
    apply mul_left_cancel₀ hq.ne'
    rw [mul_add,mul_sum]
    have div (i) : q * (a i * Q (z (e i)) n) = w (e i) * Q (z (e i)) n := by
      unfold a
      rw [← mul_assoc,mul_div_cancel₀ _ hq.ne']
    simp_rw [div]
    linarith
  have total := eq 0 (Nat.zero_le _)
  simp only [zero,Q,mul_one] at total
  have hp : 0 ≤ ∑ i, a i := sum_nonneg fun i _ => nn i
  exact ⟨hm,by linarith,_,a,fun i => z (e i),nn,by linarith,eq⟩

end
end Erdos64.Tree
