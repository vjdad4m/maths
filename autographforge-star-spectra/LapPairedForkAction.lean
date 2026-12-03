import LapPairedForkMatrix

open Matrix SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

def pairedForkAction (f : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![3*f 0-f 1-f 2-f 3, 2*f 1-f 0-f 2, 2*f 2-f 0-f 1, 2*f 3-f 0-f 4, f 4-f 3]

theorem paired_fork_lap_action (f : Fin 5 → ℝ) :
    (pairedFork.lapMatrix ℝ).mulVec f=pairedForkAction f := by
  funext i
  rw [paired_fork_lap_matrix]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, pairedForkAction] <;> ring

#print axioms paired_fork_lap_action
end LapComplement
