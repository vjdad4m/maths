import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace LapComplement

/-- An upper bound on this two-dimensional Rayleigh quotient bounds the
larger root of the compressed matrix. -/
theorem two_mode_upper (d a b s : ℝ)
    (h : ∀ t u : ℝ, (d-a)*t^2+2*b*t*u+(d+a)*u^2 ≤ s*(t^2+u^2)) :
    d+Real.sqrt (a^2+b^2) ≤ s := by
  let k := Real.sqrt (a^2+b^2)
  change d+k≤s
  have kk : k^2=a^2+b^2 := Real.sq_sqrt (by positivity)

  by_cases z : k+a=0
  · have m := h 1 0
    simp at m
    linarith
  · have pn : 0 < b^2+(k+a)^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero z)
    apply le_of_mul_le_mul_right _ pn
    have e : (d-a)*b^2+2*b*b*(k+a)+(d+a)*(k+a)^2 =
        (d+k)*(b^2+(k+a)^2) := by
      linear_combination -(k+a)*kk
    rw [←e]
    exact h b (k+a)

#print axioms two_mode_upper
end LapComplement
