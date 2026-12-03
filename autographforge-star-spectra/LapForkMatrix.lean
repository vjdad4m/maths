import LapForkIntegerMatrix

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000
theorem fork_lap_real_entry (i j : Fin 5) :
    (forkGraph.lapMatrix ℝ) i j=(forkInt i j:ℝ) := by
  rw [←fork_lap_int]
  simp only [SimpleGraph.lapMatrix,degMatrix,Matrix.sub_apply,Matrix.diagonal_apply,
    adjMatrix_apply,Int.cast_sub]
  by_cases d : i=j <;> by_cases e : forkGraph.Adj i j <;> simp [d,e]

theorem fork_lap_matrix : forkGraph.lapMatrix ℝ =
    !![3,-1,-1,-1,0;
       -1,1,0,0,0;
       -1,0,1,0,0;
       -1,0,0,2,-1;
       0,0,0,-1,1] := by
  ext i j
  rw [fork_lap_real_entry]
  fin_cases i <;> fin_cases j <;> norm_num [forkInt]

#print axioms fork_lap_matrix
end LapComplement
