import LapLongForkEndpointScalars
import LapForkValueClass

namespace LapComplement

noncomputable def longForkValueClass (v : ℝ) : ℕ :=
  if v=1 then 4 else if -1<v ∧ v<0 then 5 else forkValueClass v

theorem long_class_center {v : ℝ} (h : 3<v) : longForkValueClass v=0 := by
  have n : v≠1 := by linarith only [h]
  have e : ¬(-1<v ∧ v<0) := fun q=>by linarith only [h,q.2]
  simp only [longForkValueClass,if_neg n,if_neg e,fork_class_center h]

theorem long_class_neg_one : longForkValueClass (-1)=1 := by
  norm_num [longForkValueClass,fork_class_neg_one]

theorem long_class_stem {v : ℝ} (h : v< -1) : longForkValueClass v=3 := by
  have n : v≠1 := by linarith only [h]
  have e : ¬(-1<v ∧ v<0) := fun q=>by linarith only [h,q.1]
  simp only [longForkValueClass,if_neg n,if_neg e,fork_class_stem h]

theorem long_class_one : longForkValueClass 1=4 := by
  simp only [longForkValueClass,if_true]

theorem long_class_final {v : ℝ} (lo : -1<v) (hi : v<0) :
    longForkValueClass v=5 := by
  have n : v≠1 := by linarith only [hi]
  simp only [longForkValueClass,if_neg n,if_pos (And.intro lo hi)]

#print axioms long_class_final
end LapComplement
