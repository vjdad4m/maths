import LapLongForkEndpoint
import LapLongForkScalarRoot

open Matrix Polynomial Module.End
namespace LapComplement

/-- Eliminate the five coordinates of any eigenvector with eigenvalue
above four. Its value satisfies the same cubic. -/
theorem long_fork_large_root_is_cubic {x : ℝ} (gt : 4<x)
    (r : (longFork.lapMatrix ℝ).charpoly.IsRoot x) :
    longForkCubic x=0 := by
  let T : Module.End ℝ (Fin 6→ℝ) := (longFork.lapMatrix ℝ).toLin'
  have r' : T.charpoly.IsRoot x := by simpa only [T,Matrix.charpoly_toLin'] using r
  obtain ⟨f,hf,ne⟩ := ((hasEigenvalue_iff_isRoot_charpoly T _).mpr r').exists_hasEigenvector
  have act : (longFork.lapMatrix ℝ).mulVec f=x • f := (mem_eigenspace_iff).mp hf
  rw [long_fork_lap_action] at act
  have h0 := congrFun act (0:Fin 6)
  have h1 := congrFun act (1:Fin 6)
  have h2 := congrFun act (2:Fin 6)
  have h3 := congrFun act (3:Fin 6)
  have h4 := congrFun act (4:Fin 6)
  have h5 := congrFun act (5:Fin 6)
  change 3*f 0-f 1-f 2-f 3=x*f 0 at h0
  change f 1-f 0=x*f 1 at h1
  change f 2-f 0=x*f 2 at h2
  change 2*f 3-f 0-f 4=x*f 3 at h3
  change 2*f 4-f 3-f 5=x*f 4 at h4
  change f 5-f 4=x*f 5 at h5
  rcases long_fork_elimination_nonzero x _ _ _ _ _ _ gt h0 h1 h2 h3 h4 h5 with z|⟨c,a,b,d,e,w⟩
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
    · exact w

theorem longForkEndpoint_greatest :
    IsGreatest {x : ℝ | (longFork.lapMatrix ℝ).charpoly.IsRoot x} longForkEndpoint := by
  refine ⟨longForkEndpoint_root,fun x r=>?_⟩
  have hi : 4<longForkEndpoint := lt_trans (by norm_num : (4:ℝ)<59/14) longForkEndpoint_spec.1
  by_contra! h
  have gt : 4<x := hi.trans h
  have inc := longForkCubic_mono (show longForkEndpoint ∈ Set.Ici 4 from hi.le)
    (show x ∈ Set.Ici 4 from gt.le) h
  rw [longForkEndpoint_spec.2.2, long_fork_large_root_is_cubic gt r] at inc
  exact (lt_irrefl _ inc)

#print axioms longForkEndpoint_greatest
end LapComplement
