import DoubleStarParameters
import TreeMatchingTotalBound
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

open SimpleGraph ClawFreeTree DoubleStarSpine
open scoped BigOperators

namespace DoubleStarSpine
set_option maxHeartbeats 2000000

/-- Exact extremizers for the sharp all-tree replacement inequality. -/
theorem sharp (k : ℕ) (hk : 0<k) :
    2*matchingNumber (G k)+2=3*CompleteCycle.totalNumber (G k) := by
  rw [matching_exact,total_exact]
  omega

theorem every_large_fails (k : ℕ) (hk : 2≤k) :
    (G k).IsTree ∧ (∀ v,(G k).degree v≤3) ∧ 2≤Fintype.card (V k) ∧
      CompleteCycle.totalNumber (G k)<matchingNumber (G k) := by
  refine ⟨tree k (by omega),subcubic k,?_,?_⟩
  · rw [order]; omega
  · rw [matching_exact,total_exact]; omega

theorem row1477_false :
    (G 2).IsTree ∧ (∀ v,(G 2).degree v≤3) ∧ Fintype.card (V 2)=12 ∧
      CompleteCycle.totalNumber (G 2)=4 ∧ matchingNumber (G 2)=5 :=
  ⟨tree 2 (by decide),subcubic 2,order 2,total_exact 2,matching_exact 2⟩

/-- No smaller leading coefficient survives any additive allowance. -/
theorem slope_optimal (c A : ℚ) (hc : c<3/2) :
    ∃ k : ℕ,2≤k ∧ c*(CompleteCycle.totalNumber (G k):ℚ)+A<(matchingNumber (G k):ℚ) := by
  have pos : 0<3-2*c := by linarith
  obtain ⟨k,h⟩ := exists_nat_gt (max 1 ((A+1)/(3-2*c)))
  have lo : (1:ℚ)<k := (le_max_left _ _).trans_lt h
  have hk : 2≤k := by exact_mod_cast lo
  have w := (div_lt_iff₀ pos).mp ((le_max_right _ _).trans_lt h)
  refine ⟨k,hk,?_⟩
  rw [total_exact,matching_exact]
  push_cast [Nat.cast_sub (by omega : 1≤k)]
  linarith

#print axioms sharp
#print axioms row1477_false
#print axioms slope_optimal
end DoubleStarSpine
