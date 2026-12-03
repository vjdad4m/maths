import LapForkEndpointCoordinates

namespace LapComplement

noncomputable def forkValueClass (v : ℝ) : ℕ :=
  if 3<v then 0 else if v = -1 then 1 else if v < -1 then 3 else 4

theorem fork_class_center {v : ℝ} (h : 3<v) : forkValueClass v=0 := by
  simp only [forkValueClass,if_pos h]

theorem fork_class_neg_one : forkValueClass (-1)=1 := by
  have n : ¬(3:ℝ)< -1 := by norm_num
  simp only [forkValueClass,if_neg n,if_true]

theorem fork_class_stem {v : ℝ} (h : v< -1) : forkValueClass v=3 := by
  have n : ¬3<v := by linarith only [h]
  simp only [forkValueClass,if_neg n,if_neg (ne_of_lt h),if_pos h]

theorem fork_class_tip {v : ℝ} (lo : 0<v) (hi : v<1) : forkValueClass v=4 := by
  have n : ¬3<v := by linarith only [hi]
  have e : v≠ -1 := by linarith only [lo]
  have t : ¬v< -1 := by linarith only [lo]
  simp only [forkValueClass,if_neg n,if_neg e,if_neg t]

#print axioms fork_class_tip
end LapComplement
