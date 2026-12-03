import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Basic

open Polynomial
namespace StarLapRoots

noncomputable def model (r : ℝ) (m : ℕ) : ℝ[X] := X*(X-C r)*(X-1)^m

theorem eval_model (r a : ℝ) (m : ℕ) :
    (model r m).eval a = a*(a-r)*(a-1)^m := by
  simp only [model,eval_mul,eval_sub,eval_X,eval_C,eval_pow,eval_one]

theorem greatest (r : ℝ) (m : ℕ) (hr : 1≤r) :
    IsGreatest {a : ℝ | (model r m).IsRoot a} r := by
  have q : (0:ℝ) ≤ r := le_trans zero_le_one hr
  constructor
  · change (model r m).eval r=0
    rw [eval_model,sub_self,mul_zero,zero_mul]
  · intro a h
    change (model r m).eval a=0 at h
    rw [eval_model,mul_eq_zero,mul_eq_zero] at h
    rcases h with (z|z)|z
    · exact z.symm ▸ q
    · exact le_of_eq (sub_eq_zero.mp z)
    · have e : a-1=0 := by
        by_contra w
        exact pow_ne_zero _ w z
      exact (sub_eq_zero.mp e).symm ▸ hr

#print axioms greatest
end StarLapRoots
