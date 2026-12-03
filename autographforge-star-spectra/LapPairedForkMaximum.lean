import LapPairedForkRoot

open Matrix Polynomial Module.End
namespace LapComplement

theorem paired_fork_attains_sharp_gap :
    IsGreatest {x : ℝ | (pairedFork.lapMatrix ℝ).charpoly.IsRoot x} forkEndpoint := by
  have gt : 4<forkEndpoint := by linarith only [forkEndpoint_spec.1]
  refine ⟨?_,fun a r=>?_⟩
  · let f := forkEigenVec forkEndpoint
    have act : (pairedFork.lapMatrix ℝ).mulVec f = forkEndpoint • f := by
      rw [paired_fork_lap_action,paired_action_equal f (by rfl),←fork_lap_action]
      exact fork_eigen_action forkEndpoint_spec.2.2
    have ne : f≠0 := by
      intro h
      have q := congrFun h (1:Fin 5)
      change (-1:ℝ)=0 at q
      norm_num at q
    let T : Module.End ℝ (Fin 5→ℝ) := (pairedFork.lapMatrix ℝ).toLin'
    have eigen : T.HasEigenvector forkEndpoint f := ⟨(mem_eigenspace_iff).mpr act,ne⟩
    have q := (hasEigenvalue_iff_isRoot_charpoly T _).mp (hasEigenvalue_of_hasEigenvector eigen)
    change (pairedFork.lapMatrix ℝ).charpoly.IsRoot forkEndpoint
    simpa only [T,Matrix.charpoly_toLin'] using q
  · by_contra! h
    exact (not_le_of_gt h) (forkEndpoint_greatest.2
      (paired_fork_large_root_of_fork (gt.trans h) r))

#print axioms paired_fork_attains_sharp_gap
end LapComplement
