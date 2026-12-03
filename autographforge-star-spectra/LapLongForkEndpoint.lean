import LapLongForkCubicExists

open Matrix Polynomial
namespace LapComplement

noncomputable def longForkEndpoint : ℝ := Classical.choose exists_long_fork_cubic_root

theorem longForkEndpoint_spec : (59:ℝ)/14<longForkEndpoint ∧ longForkEndpoint<17/4 ∧
    longForkCubic longForkEndpoint=0 := Classical.choose_spec exists_long_fork_cubic_root

theorem longForkEndpoint_root : (longFork.lapMatrix ℝ).charpoly.IsRoot longForkEndpoint :=
  long_fork_eigen_of_cubic longForkEndpoint_spec.2.2

#print axioms longForkEndpoint_root
end LapComplement
