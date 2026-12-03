import RankOneEigenShift

open Finset Matrix Polynomial
namespace LapComplement
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A strictly positive eigenvector of an entrywise nonnegative real
matrix witnesses an upper bound on the modulus of every real root. -/
theorem positive_mode_root_bound (A : Matrix V V ℝ) (w : V→ℝ) (a t : ℝ)
    (nn : ∀ i j,0≤A i j) (wp : ∀ i,0<w i)
    (aw : A.mulVec w=a • w) (rt : A.charpoly.IsRoot t) :
    |t|≤a := by
  obtain ⟨v,av,nv⟩ := (root_iff_nonzero_vector A t).mp rt
  have some : ∃ j,v j≠0 := by
    by_contra! h
    exact nv (funext h)
  obtain ⟨j,hj⟩ := some
  let r (i : V) := |v i|/w i
  obtain ⟨i,_,maxi⟩ := exists_max_image univ r ⟨j,mem_univ _⟩
  have rp : 0<r i :=
    (div_pos (abs_pos.mpr hj) (wp j)).trans_le (maxi j (mem_univ _))
  have pi : 0 < |v i| := by
    by_contra! p
    have eq := le_antisymm p (abs_nonneg (v i))
    have z : r i=0 := by simp only [r,eq,zero_div]
    exact rp.ne' z
  have p (k : V) : |v k|≤r i*w k := (div_le_iff₀ (wp k)).mp (maxi k (mem_univ _))
  have awi := congrFun aw i
  change A.mulVec w i=a*w i at awi
  have avi := congrFun av i
  change A.mulVec v i=t*v i at avi
  have rwid : r i*w i=|v i| := div_mul_cancel₀ _ (wp i).ne'
  apply le_of_mul_le_mul_right _ pi
  calc
    |t| * |v i| = |A.mulVec v i| := by rw [avi,abs_mul]
    _ ≤ ∑ k : V,A i k* |v k| := by
      unfold Matrix.mulVec dotProduct
      have q := abs_sum_le_sum_abs (fun k : V=> A i k*v k) (univ : Finset V)
      simpa only [abs_mul,abs_of_nonneg (nn i _)] using q
    _ ≤ ∑ k : V,A i k*(r i*w k) :=
      sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (p k) (nn i k))
    _ = r i*A.mulVec w i := by
      unfold Matrix.mulVec dotProduct
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = a* |v i| := by rw [awi,←rwid]; ring

#print axioms positive_mode_root_bound
end LapComplement
