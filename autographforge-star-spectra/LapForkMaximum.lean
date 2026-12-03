import LapForkEndpoint
import LapForkElimination

open Matrix Polynomial Module.End
namespace LapComplement

/-- Eliminate the five coordinates of any eigenvector with eigenvalue
above four. Its value satisfies the same cubic. -/
theorem fork_large_root_is_cubic {x : ℝ} (gt : 4<x)
    (r : (forkGraph.lapMatrix ℝ).charpoly.IsRoot x) :
    forkCubic x=0 := by
  let T : Module.End ℝ (Fin 5→ℝ) := (forkGraph.lapMatrix ℝ).toLin'
  have r' : T.charpoly.IsRoot x := by simpa only [T,Matrix.charpoly_toLin'] using r
  obtain ⟨f,hf,ne⟩ := ((hasEigenvalue_iff_isRoot_charpoly T _).mpr r').exists_hasEigenvector
  have act : (forkGraph.lapMatrix ℝ).mulVec f=x • f := (mem_eigenspace_iff).mp hf
  rw [fork_lap_action] at act
  have h0 := congrFun act (0:Fin 5)
  have h1 := congrFun act (1:Fin 5)
  have h2 := congrFun act (2:Fin 5)
  have h3 := congrFun act (3:Fin 5)
  have h4 := congrFun act (4:Fin 5)
  change 3*f 0-f 1-f 2-f 3=x*f 0 at h0
  change f 1-f 0=x*f 1 at h1
  change f 2-f 0=x*f 2 at h2
  change 2*f 3-f 0-f 4=x*f 3 at h3
  change f 4-f 3=x*f 4 at h4
  rcases fork_elimination_nonzero x _ _ _ _ _ gt h0 h1 h2 h3 h4 with z|⟨c,a,b,d,e⟩
  · exact z
  · exfalso
    apply ne
    funext j
    fin_cases j
    · exact c
    · exact a
    · exact b
    · exact d
    · exact e

theorem forkEndpoint_greatest :
    IsGreatest {x : ℝ | (forkGraph.lapMatrix ℝ).charpoly.IsRoot x} forkEndpoint := by
  refine ⟨forkEndpoint_root,fun x r=>?_⟩
  have hi : 4<forkEndpoint := by linarith [forkEndpoint_spec.1]
  by_contra! h
  have gt : 4<x := hi.trans h
  have inc := forkCubic_mono (show forkEndpoint ∈ Set.Ici 4 from hi.le)
    (show x ∈ Set.Ici 4 from gt.le) h
  rw [forkEndpoint_spec.2.2, fork_large_root_is_cubic gt r] at inc
  exact (lt_irrefl _ inc)

#print axioms forkEndpoint_greatest
end LapComplement
