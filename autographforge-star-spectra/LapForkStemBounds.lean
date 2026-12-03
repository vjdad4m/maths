import LapForkEigen

namespace LapComplement

theorem fork_center_bounds {x : ℝ} (lo : (25:ℝ)/6<x) : 3<x-1 := by linarith only [lo]

theorem fork_stem_rewrite (x : ℝ) : forkStem x=2-(x-3)*(x-1) := by
  unfold forkStem
  ring

theorem fork_stem_bounds {x : ℝ} (lo : (25:ℝ)/6<x) (hi : x<21/5) :
    -2<forkStem x ∧ forkStem x< -1 := by
  have hp : (7:ℝ)/6≤x-3 := by linarith only [lo]
  have hq : (19:ℝ)/6≤x-1 := by linarith only [lo]
  have hP : x-3≤(6:ℝ)/5 := by linarith only [hi]
  have hQ : x-1≤(16:ℝ)/5 := by linarith only [hi]
  have xn : 0≤x-3 := by linarith only [lo]
  have yn : 0≤x-1 := by linarith only [lo]
  have lower : (7:ℝ)/6*(19/6)≤(x-3)*(x-1) :=
    mul_le_mul hp hq (by norm_num) xn
  have upper : (x-3)*(x-1)≤(6:ℝ)/5*(16/5) :=
    mul_le_mul hP hQ yn (by norm_num)
  rw [fork_stem_rewrite]
  constructor
  · linarith only [upper]
  · linarith only [lower]

#print axioms fork_stem_bounds
end LapComplement
