import LapPairedForkGraph

open Matrix SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

def pairedForkInt : Matrix (Fin 5) (Fin 5) ℤ :=
    !![3,-1,-1,-1,0;
       -1,2,-1,0,0;
       -1,-1,2,0,0;
       -1,0,0,2,-1;
       0,0,0,-1,1]

theorem paired_fork_lap_int (i j : Fin 5) :
    (pairedFork.lapMatrix ℤ) i j=pairedForkInt i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

#print axioms paired_fork_lap_int
end LapComplement
