import LapForkStemBounds

namespace LapComplement
theorem fork_tip_bounds {x : ℝ} (p : 3<x-1) (hd : -2<forkStem x ∧ forkStem x< -1)
    (z : forkCubic x=0) : 0<forkTip x ∧ forkTip x<1 := by
  have eq := fork_tip_eq z
  have tip : (x-1)*forkTip x= -forkStem x := by linear_combination -eq
  have xpos : 0≤x-1 := by linarith
  constructor
  · by_contra! h
    have q := mul_nonpos_of_nonneg_of_nonpos xpos h
    rw [tip] at q
    linarith only [q,hd.2]
  · by_contra! h
    have q := mul_le_mul_of_nonneg_left h xpos
    rw [mul_one,tip] at q
    linarith only [p,q,hd.1]

#print axioms fork_tip_bounds
end LapComplement
