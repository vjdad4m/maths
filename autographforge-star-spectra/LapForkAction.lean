import LapForkMatrix

open Matrix
namespace LapComplement

def forkAction (f : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![3*f 0-f 1-f 2-f 3, f 1-f 0, f 2-f 0, 2*f 3-f 0-f 4, f 4-f 3]

theorem fork_lap_action (f : Fin 5 → ℝ) :
    (forkGraph.lapMatrix ℝ).mulVec f=forkAction f := by
  funext i
  rw [fork_lap_matrix]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, forkAction] <;> ring

#print axioms fork_lap_action
end LapComplement
