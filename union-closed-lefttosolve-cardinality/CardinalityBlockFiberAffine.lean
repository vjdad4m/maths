import CardinalityBlockFiber

namespace UnionClosedBoundary
open Finset

/-- The contribution of outside points to a block pattern depends
only on the excess of present representative points over absent ones. -/
def blockFiberSlope {n : ℕ} (P : Finset (Fin n)) : ℤ :=
  ∑ i : Fin n, if i∈P then 1 else -1

theorem blockFiberWeight_affine {n : ℕ} (sizes : Fin n → ℕ) (r : ℕ) (P : Finset (Fin n)) :
    blockFiberWeight sizes r P=blockFiberWeight sizes 0 P+(r:ℤ)*blockFiberSlope P := by
  classical
  unfold blockFiberWeight blockFiberSlope
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  push_cast
  by_cases q : i∈P
  · simp [q,add_comm]
  · simp [q,add_comm]
    omega

/-- For one fiber, checking the two endpoint outside sizes suffices
for every intermediate outside size. -/
theorem blockFiber_endpoints {n : ℕ} (sizes : Fin n → ℕ) (H : Finset (Finset (Fin n))) (R : ℕ)
    (bot : 0≤∑ Q∈H,blockFiberWeight sizes 0 Q)
    (top : 0≤∑ Q∈H,blockFiberWeight sizes R Q) :
    ∀ r≤R, 0≤∑ Q∈H,blockFiberWeight sizes r Q := by
  intro r le
  have aff (u : ℕ) : (∑ Q∈H,blockFiberWeight sizes u Q)=
      (∑ Q∈H,blockFiberWeight sizes 0 Q)+(u:ℤ)*∑ Q∈H,blockFiberSlope Q := by
    simp_rw [blockFiberWeight_affine sizes u]
    rw [sum_add_distrib,←mul_sum]
  rw [aff r]
  by_cases h : 0≤∑ Q∈H,blockFiberSlope Q
  · exact add_nonneg bot (Int.mul_nonneg (Int.natCast_nonneg r) h)
  · have b := Int.mul_le_mul_of_nonpos_right (show (r:ℤ)≤(R:ℤ) by exact_mod_cast le) (le_of_not_ge h)
    rw [aff R] at top
    omega

#print axioms blockFiberWeight_affine
#print axioms blockFiber_endpoints
end UnionClosedBoundary
