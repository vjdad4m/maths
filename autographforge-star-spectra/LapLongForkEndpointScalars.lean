import LapLongForkEndpoint
import LapForkStemBounds

namespace LapComplement

theorem long_fork_fourth_eq (x : ℝ) :
    longForkFourth x=longForkCubic x+1 := by
  unfold longForkFourth longForkCubic forkStem
  ring

theorem long_fork_fourth_of_cubic {x : ℝ} (z : longForkCubic x=0) :
    longForkFourth x=1 := by rw [long_fork_fourth_eq,z,zero_add]

theorem long_fork_stem_lt {x : ℝ} (lo : (59:ℝ)/14<x) : forkStem x< -1 := by
  have hp : (7:ℝ)/6≤x-3 := by linarith only [lo]
  have hq : (19:ℝ)/6≤x-1 := by linarith only [lo]
  have xn : 0≤x-3 := by linarith only [lo]
  have lower : (7:ℝ)/6*(19/6)≤(x-3)*(x-1) := mul_le_mul hp hq (by norm_num) xn
  rw [fork_stem_rewrite]
  linarith only [lower]

theorem long_fork_fifth_bounds {x : ℝ} (lo : (59:ℝ)/14<x) (z : longForkCubic x=0) :
    -1<longForkFifth x ∧ longForkFifth x<0 := by
  have h := long_fork_last_equation z
  rw [long_fork_fourth_of_cubic z] at h
  have eq : (x-1)*longForkFifth x= -1 := by linear_combination -h
  have pos : 0≤x-1 := by linarith only [lo]
  constructor
  · by_contra! h
    have q := mul_le_mul_of_nonneg_left h pos
    rw [eq,mul_neg_one] at q
    linarith only [q,lo]
  · by_contra! h
    have q := mul_nonneg pos h
    rw [eq] at q
    linarith only [q]

#print axioms long_fork_fifth_bounds
end LapComplement
