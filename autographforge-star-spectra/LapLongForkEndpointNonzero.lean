import LapLongForkEndpointScalars

namespace LapComplement

theorem long_fork_endpoint_nonzero (i : Fin 6) : longForkVec longForkEndpoint i≠0 := by
  fin_cases i
  · change longForkEndpoint-1≠0
    exact ne_of_gt (by linarith only [longForkEndpoint_spec.1])
  · change (-1:ℝ)≠0
    norm_num
  · change (-1:ℝ)≠0
    norm_num
  · change forkStem longForkEndpoint≠0
    have q := long_fork_stem_lt longForkEndpoint_spec.1
    linarith only [q]
  · change longForkFourth longForkEndpoint≠0
    rw [long_fork_fourth_of_cubic longForkEndpoint_spec.2.2]
    norm_num
  · change longForkFifth longForkEndpoint≠0
    exact ne_of_lt (long_fork_fifth_bounds longForkEndpoint_spec.1 longForkEndpoint_spec.2.2).2

#print axioms long_fork_endpoint_nonzero
end LapComplement
