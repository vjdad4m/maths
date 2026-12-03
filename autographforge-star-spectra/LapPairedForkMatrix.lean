import LapPairedForkInt

open Matrix SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

theorem paired_fork_lap_real_entry (i j : Fin 5) :
    (pairedFork.lapMatrix ℝ) i j=(pairedForkInt i j:ℝ) := by
  rw [←paired_fork_lap_int]
  simp only [SimpleGraph.lapMatrix,degMatrix,Matrix.sub_apply,Matrix.diagonal_apply,
    adjMatrix_apply,Int.cast_sub]
  by_cases d : i=j <;> by_cases e : pairedFork.Adj i j <;> simp [d,e]

theorem paired_fork_lap_matrix : pairedFork.lapMatrix ℝ =
    !![3,-1,-1,-1,0;
       -1,2,-1,0,0;
       -1,-1,2,0,0;
       -1,0,0,2,-1;
       0,0,0,-1,1] := by
  ext i j
  rw [paired_fork_lap_real_entry]
  fin_cases i <;> fin_cases j <;> norm_num [pairedForkInt]

#print axioms paired_fork_lap_matrix
end LapComplement
