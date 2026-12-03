import LapForkEndpoint
import LapForkScalarBounds

namespace LapComplement

theorem fork_endpoint_center : 3 < forkEndpoint-1 := fork_center_bounds forkEndpoint_spec.1
theorem fork_endpoint_stem : -2<forkStem forkEndpoint ∧ forkStem forkEndpoint< -1 :=
  fork_stem_bounds forkEndpoint_spec.1 forkEndpoint_spec.2.1
theorem fork_endpoint_tip : 0<forkTip forkEndpoint ∧ forkTip forkEndpoint<1 :=
  fork_tip_bounds fork_endpoint_center fork_endpoint_stem forkEndpoint_spec.2.2

theorem fork_endpoint_vec_ne_zero (i : Fin 5) : forkEigenVec forkEndpoint i≠0 := by
  fin_cases i
  · change forkEndpoint-1≠0
    linarith only [fork_endpoint_center]
  · change (-1:ℝ)≠0
    norm_num
  · change (-1:ℝ)≠0
    norm_num
  · change forkStem forkEndpoint≠0
    linarith only [fork_endpoint_stem.2]
  · change forkTip forkEndpoint≠0
    linarith only [fork_endpoint_tip.1]

#print axioms fork_endpoint_vec_ne_zero
end LapComplement
