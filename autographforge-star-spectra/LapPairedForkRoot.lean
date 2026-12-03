import LapForkMaximum
import LapPairedForkEqual

open Matrix Polynomial Module.End
namespace LapComplement

theorem paired_fork_large_root_of_fork {x : ℝ} (gt : 4<x)
    (r : (pairedFork.lapMatrix ℝ).charpoly.IsRoot x) :
    (forkGraph.lapMatrix ℝ).charpoly.IsRoot x := by
  let T : Module.End ℝ (Fin 5→ℝ) := (pairedFork.lapMatrix ℝ).toLin'
  have r' : T.charpoly.IsRoot x := by simpa only [T,Matrix.charpoly_toLin'] using r
  obtain ⟨f,hf,ne⟩ := ((hasEigenvalue_iff_isRoot_charpoly T _).mpr r').exists_hasEigenvector
  have act : (pairedFork.lapMatrix ℝ).mulVec f=x • f := (mem_eigenspace_iff).mp hf
  rw [paired_fork_lap_action] at act
  have h1 := congrFun act (1:Fin 5)
  have h2 := congrFun act (2:Fin 5)
  change 2*f 1-f 0-f 2=x*f 1 at h1
  change 2*f 2-f 0-f 1=x*f 2 at h2
  have same := paired_scalar_equal x _ _ _ gt h1 h2
  rw [paired_action_equal f same,←fork_lap_action] at act
  let F : Module.End ℝ (Fin 5→ℝ) := (forkGraph.lapMatrix ℝ).toLin'
  have eig : F.HasEigenvector x f := ⟨(mem_eigenspace_iff).mpr act,ne⟩
  have q := (hasEigenvalue_iff_isRoot_charpoly F _).mp (hasEigenvalue_of_hasEigenvector eig)
  simpa only [F,Matrix.charpoly_toLin'] using q

#print axioms paired_fork_large_root_of_fork
end LapComplement
